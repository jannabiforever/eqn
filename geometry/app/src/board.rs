//! The board: a construction, how it is viewed and what the mouse is doing.

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use eqn_poly::real_algebraic::RealAlgebraic;
use geometry_core::construction::{Construction, Id, Object};
use geometry_core::scalar::ratio;
use geometry_core::shape::Shape;
use geometry_core::view::View;
use gpui::prelude::*;
use gpui::{
    Context, FontWeight, IntoElement, MouseButton, MouseDownEvent, MouseMoveEvent, MouseUpEvent,
    Render, ScrollEvent, SharedString, Task, Window, canvas, div, px, rgb,
};

use crate::scene::{Item, Role, Scene};

/// What a click does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tool {
    Move,
    Point,
    Line,
    Circle,
    Intersect,
}

impl Tool {
    const ALL: [Self; 5] = [
        Self::Move,
        Self::Point,
        Self::Line,
        Self::Circle,
        Self::Intersect,
    ];

    fn label(self) -> &'static str {
        match self {
            Self::Move => "Move",
            Self::Point => "Point",
            Self::Line => "Line",
            Self::Circle => "Circle",
            Self::Intersect => "Intersect",
        }
    }

    fn hint(self) -> &'static str {
        match self {
            Self::Move => "Drag a blue point, or the background to pan. Scroll to zoom.",
            Self::Point => "Click to place a point on the grid.",
            Self::Line => "Click two points (or empty space) to draw the line through them.",
            Self::Circle => "Click the center, then a point on the circle.",
            Self::Intersect => "Click two lines or circles to mark where they meet.",
        }
    }
}

enum Drag {
    Point(Id),
    Pan { last: (f64, f64) },
}

/// How close in pixels the mouse must be to pick an object.
const POINT_REACH: f64 = 10.0;
const CURVE_REACH: f64 = 6.0;

pub struct Board {
    construction: Construction,
    floating: Vec<Shape<f64>>,
    /// The exact shapes, or `None` while they are computed.
    exact: Option<Vec<Shape<RealAlgebraic>>>,
    exact_job: Option<Task<()>>,
    /// Set to stop the job that is running when a newer one starts.
    exact_cancel: Arc<AtomicBool>,
    generation: u64,
    view: View,
    centered: bool,
    tool: Tool,
    picks: Vec<Id>,
    drag: Option<Drag>,
    hover: Option<Id>,
}

impl Board {
    /// Two circles of radius `|AB|` around `A` and `B`, the line `AB`, and the
    /// two points where the circles meet.
    pub fn demo() -> Self {
        let mut construction = Construction::new();
        let a = construction.add(Object::Free {
            x: ratio(-1, 1),
            y: ratio(0, 1),
        });
        let b = construction.add(Object::Free {
            x: ratio(1, 1),
            y: ratio(0, 1),
        });
        let first = construction.add(Object::Circle {
            center: a,
            through: b,
        });
        let second = construction.add(Object::Circle {
            center: b,
            through: a,
        });
        for branch in 0..2 {
            construction.add(Object::Meeting {
                first,
                second,
                branch,
            });
        }
        construction.add(Object::Line { through: [a, b] });
        let mut board = Self {
            floating: Vec::new(),
            exact: None,
            exact_job: None,
            exact_cancel: Arc::new(AtomicBool::new(false)),
            generation: 0,
            construction,
            view: View {
                origin: (550.0, 360.0),
                scale: 110.0,
            },
            centered: false,
            tool: Tool::Move,
            picks: Vec::new(),
            drag: None,
            hover: None,
        };
        board.floating = board.construction.evaluate();
        board
    }

    fn name(&self, id: Id) -> String {
        let objects = self.construction.objects();
        let same = |o: &Object| std::mem::discriminant(o) == std::mem::discriminant(&objects[id.0]);
        let rank = objects[..id.0].iter().filter(|o| same(o)).count();
        match &objects[id.0] {
            Object::Free { .. } | Object::Meeting { .. } => {
                let points = objects[..=id.0]
                    .iter()
                    .filter(|o| matches!(o, Object::Free { .. } | Object::Meeting { .. }))
                    .count()
                    - 1;
                let letter = (b'A' + (points % 26) as u8) as char;
                match points / 26 {
                    0 => letter.to_string(),
                    n => format!("{letter}{n}"),
                }
            }
            Object::Line { .. } => format!("l{}", rank + 1),
            Object::Circle { .. } => format!("c{}", rank + 1),
        }
    }

    fn is_point(&self, id: Id) -> bool {
        matches!(
            self.construction.get(id),
            Some(Object::Free { .. } | Object::Meeting { .. })
        )
    }

    fn refresh_floating(&mut self) {
        self.floating = self.construction.evaluate();
    }

    /// Evaluates the construction over the real algebraic numbers on a
    /// background thread. A newer call makes an older result obsolete, and
    /// the older job stops before its next object.
    pub fn compute_exact(&mut self, cx: &mut Context<Self>) {
        self.exact_cancel.store(true, Ordering::Relaxed);
        self.exact_cancel = Arc::new(AtomicBool::new(false));
        self.generation += 1;
        self.exact = None;
        let generation = self.generation;
        let construction = self.construction.clone();
        let cancel = self.exact_cancel.clone();
        self.exact_job = Some(cx.spawn(async move |this, cx| {
            let shapes = cx
                .background_executor()
                .spawn(async move {
                    construction.evaluate_until::<RealAlgebraic>(|| cancel.load(Ordering::Relaxed))
                })
                .await;
            let Some(shapes) = shapes else {
                return;
            };
            this.update(cx, |this, cx| {
                if this.generation == generation {
                    this.exact = Some(shapes);
                    cx.notify();
                }
            })
            .ok();
        }));
        cx.notify();
    }

    /// The object under `(x, y)`: the nearest point if there is one, else the
    /// nearest line or circle. With `points_only`, only points count.
    fn hit(&self, x: f64, y: f64, points_only: bool) -> Option<Id> {
        let mut best: Option<(bool, f64, Id)> = None;
        for (index, shape) in self.floating.iter().enumerate() {
            let id = Id(index);
            let is_point = self.is_point(id);
            if points_only && !is_point {
                continue;
            }
            let Some(distance) = shape.distance_in_pixels(&self.view, x, y) else {
                continue;
            };
            let reach = if is_point { POINT_REACH } else { CURVE_REACH };
            if distance > reach {
                continue;
            }
            let better = match best {
                None => true,
                Some((best_point, best_distance, _)) => {
                    (is_point, -distance) > (best_point, -best_distance)
                }
            };
            if better {
                best = Some((is_point, distance, id));
            }
        }
        best.map(|(_, _, id)| id)
    }

    fn add_free_point(&mut self, x: f64, y: f64, cx: &mut Context<Self>) -> Id {
        let (px, py) = self.view.snapped(x, y);
        let id = self.construction.add(Object::Free { x: px, y: py });
        self.refresh_floating();
        self.compute_exact(cx);
        id
    }

    fn press(&mut self, x: f64, y: f64, cx: &mut Context<Self>) {
        match self.tool {
            Tool::Move => {
                self.drag = match self.hit(x, y, true) {
                    Some(id) if matches!(self.construction.get(id), Some(Object::Free { .. })) => {
                        Some(Drag::Point(id))
                    }
                    Some(_) => None,
                    None => Some(Drag::Pan { last: (x, y) }),
                };
            }
            Tool::Point => {
                if self.hit(x, y, true).is_none() {
                    self.add_free_point(x, y, cx);
                }
            }
            Tool::Line | Tool::Circle => {
                let id = match self.hit(x, y, true) {
                    Some(id) => id,
                    None => self.add_free_point(x, y, cx),
                };
                if self.picks.contains(&id) {
                    return;
                }
                self.picks.push(id);
                if let [first, second] = self.picks[..] {
                    let object = match self.tool {
                        Tool::Line => Object::Line {
                            through: [first, second],
                        },
                        _ => Object::Circle {
                            center: first,
                            through: second,
                        },
                    };
                    self.construction.add(object);
                    self.picks.clear();
                    self.refresh_floating();
                    self.compute_exact(cx);
                }
            }
            Tool::Intersect => {
                let Some(id) = self.hit(x, y, false).filter(|id| !self.is_point(*id)) else {
                    return;
                };
                if self.picks.contains(&id) {
                    return;
                }
                self.picks.push(id);
                if let [first, second] = self.picks[..] {
                    self.mark_meetings(first, second);
                    self.picks.clear();
                    self.refresh_floating();
                    self.compute_exact(cx);
                }
            }
        }
        cx.notify();
    }

    /// Adds the points where `first` and `second` meet, as they would be
    /// even when the two are apart now: two lines meet once, anything else up
    /// to twice.
    fn mark_meetings(&mut self, first: Id, second: Id) {
        let both_lines = [first, second]
            .iter()
            .all(|id| matches!(self.construction.get(*id), Some(Object::Line { .. })));
        let branches = if both_lines { 1 } else { 2 };
        for branch in 0..branches {
            let known = self.construction.objects().iter().any(|object| {
                matches!(object, Object::Meeting { first: f, second: s, branch: b }
                    if *b == branch && ((*f, *s) == (first, second) || (*f, *s) == (second, first)))
            });
            if !known {
                self.construction.add(Object::Meeting {
                    first,
                    second,
                    branch,
                });
            }
        }
    }

    fn pointer_moved(&mut self, x: f64, y: f64, cx: &mut Context<Self>) {
        match &mut self.drag {
            Some(Drag::Point(id)) => {
                let id = *id;
                let (new_x, new_y) = self.view.snapped(x, y);
                let moved = !matches!(
                    self.construction.get(id),
                    Some(Object::Free { x: old_x, y: old_y }) if *old_x == new_x && *old_y == new_y
                );
                if moved {
                    self.construction.move_free(id, new_x, new_y);
                    self.refresh_floating();
                    self.generation += 1;
                    self.exact = None;
                }
            }
            Some(Drag::Pan { last }) => {
                self.view.pan(x - last.0, y - last.1);
                *last = (x, y);
            }
            None => self.hover = self.hit(x, y, false),
        }
        cx.notify();
    }

    fn released(&mut self, cx: &mut Context<Self>) {
        if matches!(self.drag.take(), Some(Drag::Point(_))) {
            self.compute_exact(cx);
        }
    }

    fn scene(&self) -> Scene {
        let items = self
            .floating
            .iter()
            .enumerate()
            .map(|(index, shape)| {
                let id = Id(index);
                let role = match self.construction.get(id) {
                    Some(Object::Free { .. }) => Role::FreePoint,
                    Some(Object::Meeting { .. }) => Role::DependentPoint,
                    _ => Role::Curve,
                };
                Item {
                    shape: shape.clone(),
                    role,
                    hovered: self.hover == Some(id),
                    picked: self.picks.contains(&id),
                }
            })
            .collect();
        Scene {
            view: self.view,
            items,
        }
    }

    fn toolbar(&self, cx: &mut Context<Self>) -> impl IntoElement {
        let buttons = Tool::ALL.map(|tool| {
            let selected = self.tool == tool;
            div()
                .id(tool.label())
                .px_3()
                .py_1()
                .rounded_md()
                .cursor_pointer()
                .bg(rgb(if selected { 0x4338ca } else { 0xffffff }))
                .text_color(rgb(if selected { 0xffffff } else { 0x111827 }))
                .hover(|style| style.bg(rgb(if selected { 0x4338ca } else { 0xeef2ff })))
                .child(tool.label())
                .on_click(cx.listener(move |this, _, _, cx| {
                    this.tool = tool;
                    this.picks.clear();
                    this.drag = None;
                    cx.notify();
                }))
        });
        div()
            .occlude()
            .absolute()
            .top(px(12.0))
            .left(px(12.0))
            .flex()
            .gap_1()
            .p_1()
            .rounded_lg()
            .border_1()
            .border_color(rgb(0xd1d5db))
            .bg(rgb(0xffffff))
            .children(buttons)
    }

    fn row_text(&self, id: Id) -> (SharedString, bool) {
        let name = self.name(id);
        if let Some(shape) = self.exact.as_ref().and_then(|exact| exact.get(id.0)) {
            return (format!("{name}: {}", shape.describe()).into(), true);
        }
        let approximate = match &self.floating[id.0] {
            Shape::Point { x, y } => format!("≈ ({x:.3}, {y:.3})"),
            Shape::Missing => "does not exist".to_owned(),
            _ => "…".to_owned(),
        };
        (format!("{name}: {approximate}").into(), false)
    }

    fn panel(&self) -> impl IntoElement {
        let rows = (0..self.construction.len()).map(|index| {
            let (text, exact) = self.row_text(Id(index));
            div()
                .text_sm()
                .text_color(rgb(if exact { 0x111827 } else { 0x9ca3af }))
                .child(text)
        });
        div()
            .occlude()
            .absolute()
            .top(px(12.0))
            .right(px(12.0))
            .w(px(360.0))
            .max_h(px(560.0))
            .flex()
            .flex_col()
            .gap_1()
            .p_3()
            .rounded_lg()
            .border_1()
            .border_color(rgb(0xd1d5db))
            .bg(rgb(0xffffff))
            .child(
                div()
                    .font_weight(FontWeight::SEMIBOLD)
                    .child(if self.exact.is_some() {
                        "Exact, over the real algebraic numbers"
                    } else {
                        "Computing exactly… (deep constructions can take long)"
                    }),
            )
            .children(rows)
    }

    fn labels(&self) -> Vec<gpui::Div> {
        self.floating
            .iter()
            .enumerate()
            .filter_map(|(index, shape)| {
                let Shape::Point { x, y } = shape else {
                    return None;
                };
                let (sx, sy) = self.view.to_screen(*x, *y);
                Some(
                    div()
                        .absolute()
                        .left(px(sx as f32 + 9.0))
                        .top(px(sy as f32 - 24.0))
                        .text_sm()
                        .text_color(rgb(0x374151))
                        .child(self.name(Id(index))),
                )
            })
            .collect()
    }
}

impl Render for Board {
    fn render(&mut self, window: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let viewport = window.viewport_size();
        if !self.centered {
            self.view.origin = (
                f32::from(viewport.width) as f64 / 2.0,
                f32::from(viewport.height) as f64 / 2.0,
            );
            self.centered = true;
        }
        let scene = self.scene();
        let (width, height) = (f32::from(viewport.width), f32::from(viewport.height));
        let position =
            |p: gpui::Point<gpui::Pixels>| (f32::from(p.x) as f64, f32::from(p.y) as f64);
        let status = format!(
            "{}{}",
            self.tool.hint(),
            match self.picks.len() {
                0 => String::new(),
                n => format!("  ({n} picked)"),
            }
        );
        div()
            .size_full()
            .relative()
            .bg(rgb(0xfafafa))
            .child(
                div()
                    .size_full()
                    .child(
                        canvas(
                            |_, _, _| {},
                            move |_, _, window, _| scene.paint(window, width, height),
                        )
                        .size_full(),
                    )
                    .on_mouse_down(
                        MouseButton::Left,
                        cx.listener(move |this, event: &MouseDownEvent, _, cx| {
                            let (x, y) = position(event.position);
                            this.press(x, y, cx);
                        }),
                    )
                    .on_mouse_move(cx.listener(move |this, event: &MouseMoveEvent, _, cx| {
                        let (x, y) = position(event.position);
                        this.pointer_moved(x, y, cx);
                    }))
                    .on_mouse_up(
                        MouseButton::Left,
                        cx.listener(|this, _: &MouseUpEvent, _, cx| this.released(cx)),
                    )
                    .on_scroll(cx.listener(move |this, event: &ScrollEvent, _, cx| {
                        let delta = event.delta.pixel_delta(px(18.0));
                        let (x, y) = position(event.position);
                        this.view.zoom_at(
                            x,
                            y,
                            (f32::from(delta.y) as f64 * 0.005).clamp(-0.25, 0.25).exp(),
                        );
                        cx.notify();
                    })),
            )
            .children(self.labels())
            .child(self.toolbar(cx))
            .child(self.panel())
            .child(
                div()
                    .absolute()
                    .left(px(12.0))
                    .bottom(px(12.0))
                    .text_sm()
                    .text_color(rgb(0x4b5563))
                    .child(status),
            )
    }
}
