//! The board: a construction, how it is viewed and what the mouse is doing.

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use eqn_poly::constructible::Constructible;
use geometry_core::construction::{Construction, Id, Object};
use geometry_core::describe::Description;
use geometry_core::scalar::{Scalar, ratio};
use geometry_core::shape::Shape;
use geometry_core::view::View;
use gpui::prelude::*;
use gpui::{
    AnyElement, Context, DispatchPhase, FontWeight, IntoElement, MouseButton, MouseDownEvent,
    MouseMoveEvent, MouseUpEvent, Render, ScrollEvent, Task, Window, canvas, div, px, rgb,
};

use crate::math_view;
use crate::scene::{Item, Role, Scene};

mod replay;

use replay::Replay;

/// What a click does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tool {
    Move,
    Point,
    Segment,
    Line,
    Circle,
    Midpoint,
    Perpendicular,
    Parallel,
    Bisector,
    Polygon,
    Intersect,
}

impl Tool {
    const ALL: [Self; 11] = [
        Self::Move,
        Self::Point,
        Self::Segment,
        Self::Line,
        Self::Circle,
        Self::Midpoint,
        Self::Perpendicular,
        Self::Parallel,
        Self::Bisector,
        Self::Polygon,
        Self::Intersect,
    ];

    fn label(self) -> &'static str {
        match self {
            Self::Move => "Move",
            Self::Point => "Point",
            Self::Segment => "Segment",
            Self::Line => "Line",
            Self::Circle => "Circle",
            Self::Midpoint => "Midpoint",
            Self::Perpendicular => "Perpendicular",
            Self::Parallel => "Parallel",
            Self::Bisector => "Bisector",
            Self::Polygon => "Polygon",
            Self::Intersect => "Intersect",
        }
    }

    fn hint(self) -> &'static str {
        match self {
            Self::Move => "Drag a blue point, or the background to pan. Scroll to zoom.",
            Self::Point => "Click to place a point on the grid.",
            Self::Segment => "Click two points (or empty space) for the segment between them.",
            Self::Line => "Click two points (or empty space) for the line through them.",
            Self::Circle => "Click the center, then a point on the circle.",
            Self::Midpoint => "Click two points for their midpoint.",
            Self::Perpendicular => "Click a point and a line or segment for the perpendicular.",
            Self::Parallel => "Click a point and a line or segment for the parallel.",
            Self::Bisector => "Click two points for their perpendicular bisector.",
            Self::Polygon => "Click the corners, then the first one again to close the polygon.",
            Self::Intersect => "Click two lines, segments or circles to mark where they meet.",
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

/// Longer exact descriptions are not shown, only an approximation.
const MAX_EXACT_CHARACTERS: usize = 300;

pub struct Board {
    construction: Construction,
    /// The constructions before each change, newest last, for undo.
    history: Vec<Construction>,
    floating: Vec<Shape<f64>>,
    /// What each object is, exactly, or `None` while that is computed.
    exact: Option<Vec<Description>>,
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
    /// A construction being played back one step at a time, if any.
    replay: Option<Replay>,
    /// The size of the window as last drawn, for fitting the view.
    viewport: (f64, f64),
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
        let mut corners = Vec::new();
        for branch in 0..2 {
            corners.push(construction.add(Object::Meeting {
                first,
                second,
                branch,
            }));
        }
        construction.add(Object::Segment { ends: [a, b] });
        construction.add(Object::Polygon {
            vertices: vec![a, b, corners[0]],
        });
        let mut board = Self {
            floating: Vec::new(),
            exact: None,
            exact_job: None,
            exact_cancel: Arc::new(AtomicBool::new(false)),
            generation: 0,
            construction,
            history: Vec::new(),
            view: View {
                origin: (550.0, 360.0),
                scale: 110.0,
            },
            centered: false,
            tool: Tool::Move,
            picks: Vec::new(),
            drag: None,
            hover: None,
            replay: None,
            viewport: (1100.0, 720.0),
        };
        board.floating = board.construction.evaluate();
        board
    }

    fn name(&self, id: Id) -> String {
        let objects = self.construction.objects();
        let group = |object: &Object| match object {
            Object::Free { .. } | Object::Meeting { .. } | Object::Midpoint { .. } => 0,
            Object::Segment { .. } => 1,
            Object::Circle { .. } => 2,
            Object::Polygon { .. } => 3,
            _ => 4,
        };
        let mine = group(&objects[id.0]);
        let rank = objects[..id.0]
            .iter()
            .filter(|object| group(object) == mine)
            .count();
        match mine {
            0 => {
                let letter = (b'A' + (rank % 26) as u8) as char;
                match rank / 26 {
                    0 => letter.to_string(),
                    n => format!("{letter}{n}"),
                }
            }
            1 => format!("s{}", rank + 1),
            2 => format!("c{}", rank + 1),
            3 => format!("P{}", rank + 1),
            _ => format!("l{}", rank + 1),
        }
    }

    fn is_point(&self, id: Id) -> bool {
        self.construction.get(id).is_some_and(Object::is_point)
    }

    /// Whether `id` is a line or a segment, something a perpendicular or a
    /// parallel can follow.
    fn is_straight(&self, id: Id) -> bool {
        matches!(
            self.floating.get(id.0),
            Some(Shape::Line { .. } | Shape::Segment { .. })
        ) || matches!(
            self.construction.get(id),
            Some(
                Object::Line { .. }
                    | Object::Segment { .. }
                    | Object::Perpendicular { .. }
                    | Object::Parallel { .. }
                    | Object::Bisector { .. }
            )
        )
    }

    fn is_circle(&self, id: Id) -> bool {
        matches!(self.construction.get(id), Some(Object::Circle { .. }))
    }

    fn refresh_floating(&mut self) {
        self.floating = self.construction.evaluate();
    }

    /// Remembers the construction so that [`Self::undo`] can bring it back.
    fn remember(&mut self) {
        self.history.push(self.construction.clone());
    }

    fn undo(&mut self, cx: &mut Context<Self>) {
        if let Some(previous) = self.history.pop() {
            self.construction = previous;
            self.picks.clear();
            self.hover = None;
            self.refresh_floating();
            self.compute_exact(cx);
        }
    }

    /// Evaluates the construction exactly on a background thread, in a tower
    /// of square roots, and describes every object. A newer call makes an
    /// older result obsolete, and the older job stops before its next object.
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
                    let tower = <Constructible as Scalar>::context();
                    let shapes = construction.evaluate_in_until::<Constructible>(&tower, || {
                        cancel.load(Ordering::Relaxed)
                    })?;
                    Some(
                        shapes
                            .iter()
                            .map(|shape| shape.description(&tower).limited(MAX_EXACT_CHARACTERS))
                            .collect::<Vec<_>>(),
                    )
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
    /// nearest line, segment or circle. With `points_only`, only points count.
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
        self.remember();
        let id = self.construction.add(Object::Free { x: px, y: py });
        self.refresh_floating();
        self.compute_exact(cx);
        id
    }

    /// The point under `(x, y)`, or a new free point there.
    fn point_at(&mut self, x: f64, y: f64, cx: &mut Context<Self>) -> Id {
        match self.hit(x, y, true) {
            Some(id) => id,
            None => self.add_free_point(x, y, cx),
        }
    }

    /// Adds `object` and clears the picks.
    fn finish(&mut self, object: Object, cx: &mut Context<Self>) {
        self.remember();
        self.construction.add(object);
        self.picks.clear();
        self.refresh_floating();
        self.compute_exact(cx);
    }

    fn press(&mut self, x: f64, y: f64, cx: &mut Context<Self>) {
        if let Some(replay) = &mut self.replay {
            // A replayed construction is looked at, not edited.
            replay.follow = false;
            self.drag = Some(Drag::Pan { last: (x, y) });
            return;
        }
        match self.tool {
            Tool::Move => {
                self.drag = match self.hit(x, y, true) {
                    Some(id) if matches!(self.construction.get(id), Some(Object::Free { .. })) => {
                        self.remember();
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
            Tool::Segment | Tool::Line | Tool::Circle | Tool::Midpoint | Tool::Bisector => {
                let id = self.point_at(x, y, cx);
                if self.picks.contains(&id) {
                    return;
                }
                self.picks.push(id);
                if let [first, second] = self.picks[..] {
                    let ends = [first, second];
                    let object = match self.tool {
                        Tool::Segment => Object::Segment { ends },
                        Tool::Line => Object::Line { through: ends },
                        Tool::Circle => Object::Circle {
                            center: first,
                            through: second,
                        },
                        Tool::Midpoint => Object::Midpoint { ends },
                        _ => Object::Bisector { ends },
                    };
                    self.finish(object, cx);
                }
            }
            Tool::Perpendicular | Tool::Parallel => {
                let id = match self.hit(x, y, false) {
                    Some(id) if self.is_point(id) || self.is_straight(id) => id,
                    Some(_) => return,
                    None if self.picks.iter().any(|id| self.is_point(*id)) => return,
                    None => self.add_free_point(x, y, cx),
                };
                let same_kind = self
                    .picks
                    .iter()
                    .any(|other| self.is_point(*other) == self.is_point(id));
                if same_kind {
                    return;
                }
                self.picks.push(id);
                if let [first, second] = self.picks[..] {
                    let (through, to) = if self.is_point(first) {
                        (first, second)
                    } else {
                        (second, first)
                    };
                    let object = match self.tool {
                        Tool::Perpendicular => Object::Perpendicular { through, to },
                        _ => Object::Parallel { through, to },
                    };
                    self.finish(object, cx);
                }
            }
            Tool::Polygon => {
                let id = self.point_at(x, y, cx);
                if self.picks.first() == Some(&id) && self.picks.len() >= 3 {
                    let vertices = self.picks.clone();
                    self.finish(Object::Polygon { vertices }, cx);
                } else if !self.picks.contains(&id) {
                    self.picks.push(id);
                }
            }
            Tool::Intersect => {
                let Some(id) = self
                    .hit(x, y, false)
                    .filter(|id| self.is_straight(*id) || self.is_circle(*id))
                else {
                    return;
                };
                if self.picks.contains(&id) {
                    return;
                }
                self.picks.push(id);
                if let [first, second] = self.picks[..] {
                    self.remember();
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
    /// even when the two are apart now: two straight objects meet once,
    /// anything else up to twice.
    fn mark_meetings(&mut self, first: Id, second: Id) {
        let branches = if self.is_circle(first) || self.is_circle(second) {
            2
        } else {
            1
        };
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
            // A drag that went nowhere is not worth an undo step.
            if self.history.last() == Some(&self.construction) {
                self.history.pop();
            }
            self.compute_exact(cx);
        }
    }

    fn scene(&self) -> Scene {
        let shown = self
            .replay
            .as_ref()
            .map_or(self.floating.len(), |r| r.shown);
        let items = self
            .floating
            .iter()
            .take(shown)
            .enumerate()
            .map(|(index, shape)| {
                let id = Id(index);
                let role = match self.construction.get(id) {
                    Some(Object::Free { .. }) => Role::FreePoint,
                    Some(Object::Meeting { .. } | Object::Midpoint { .. }) => Role::DependentPoint,
                    Some(Object::Polygon { .. }) => Role::Area,
                    _ => Role::Curve,
                };
                Item {
                    shape: shape.clone(),
                    role,
                    hovered: self.hover == Some(id),
                    picked: self.picks.contains(&id) || self.replay_current(id),
                    opacity: self.replay_opacity(id),
                }
            })
            .collect();
        Scene {
            view: self.view,
            items,
        }
    }

    fn button(
        &self,
        label: &'static str,
        selected: bool,
        enabled: bool,
        cx: &mut Context<Self>,
        on_click: impl Fn(&mut Self, &mut Context<Self>) + 'static,
    ) -> impl IntoElement {
        div()
            .id(label)
            .px_3()
            .py_1()
            .rounded_md()
            .cursor_pointer()
            .bg(rgb(if selected { 0x4338ca } else { 0xffffff }))
            .text_color(rgb(match (selected, enabled) {
                (true, _) => 0xffffff,
                (false, true) => 0x111827,
                (false, false) => 0x9ca3af,
            }))
            .hover(|style| style.bg(rgb(if selected { 0x4338ca } else { 0xeef2ff })))
            .child(label)
            .on_click(cx.listener(move |this, _, _, cx| on_click(this, cx)))
    }

    fn toolbar(&self, cx: &mut Context<Self>) -> impl IntoElement {
        let mut column = div()
            .occlude()
            .absolute()
            .top(px(12.0))
            .left(px(12.0))
            .flex()
            .flex_col()
            .gap_1()
            .p_1()
            .rounded_lg()
            .border_1()
            .border_color(rgb(0xd1d5db))
            .bg(rgb(0xffffff));
        for tool in Tool::ALL {
            column = column.child(self.button(
                tool.label(),
                self.tool == tool,
                true,
                cx,
                move |this, cx| {
                    this.tool = tool;
                    this.picks.clear();
                    this.drag = None;
                    cx.notify();
                },
            ));
        }
        column
            .child(div().h(px(1.0)).bg(rgb(0xd1d5db)))
            .child(self.button("Heptadecagon", false, true, cx, |this, cx| {
                this.start_heptadecagon(cx)
            }))
            .child(
                self.button("Undo", false, !self.history.is_empty(), cx, |this, cx| {
                    this.undo(cx)
                }),
            )
    }

    /// The row for `id`: its name and what it is, exactly if that is known.
    fn row(&self, id: Id) -> (AnyElement, bool) {
        self.row_named(id, self.name(id))
    }

    /// Like [`Self::row`], with the object called `name`.
    fn row_named(&self, id: Id, name: String) -> (AnyElement, bool) {
        let name = format!("{name}: ");
        let size = 14.0;
        let label = div()
            .text_size(px(size))
            .text_color(rgb(0x6b7280))
            .child(name);
        let description = self.exact.as_ref().and_then(|exact| exact.get(id.0));
        if let Some(description) = description
            && !matches!(description, Description::TooLong { .. })
        {
            // A formula wider than the panel scrolls sideways.
            let formula = div()
                .id(("formula", id.0))
                .flex_1()
                .min_w(px(0.0))
                .overflow_x_scroll()
                .child(math_view::describe(description, size));
            let row = div().flex().items_center().child(label).child(formula);
            return (row.into_any_element(), true);
        }
        let approximate = match &self.floating[id.0] {
            Shape::Point { x, y } => format!("\u{2248} ({x:.3}, {y:.3})"),
            Shape::Missing => "does not exist".to_owned(),
            _ => "\u{2026}".to_owned(),
        };
        // An exact value too long to read is shown by its approximation.
        let approximate = match description {
            Some(Description::TooLong { characters }) => {
                format!("{approximate} (exactly {characters} characters)")
            }
            _ => approximate,
        };
        let row = div()
            .flex()
            .items_center()
            .text_size(px(size))
            .text_color(rgb(0x9ca3af))
            .child(label)
            .child(approximate);
        (row.into_any_element(), false)
    }

    fn panel(&self) -> impl IntoElement {
        let rows: Vec<AnyElement> = (0..self.construction.len())
            .map(|index| self.row(Id(index)).0)
            .collect();
        div()
            .occlude()
            .id("objects")
            .absolute()
            .top(px(12.0))
            .right(px(12.0))
            .w(px(380.0))
            .max_h(px(600.0))
            .overflow_y_scroll()
            .flex()
            .flex_col()
            .gap_2()
            .p_3()
            .rounded_lg()
            .border_1()
            .border_color(rgb(0xd1d5db))
            .bg(rgb(0xffffff))
            .child(
                div()
                    .font_weight(FontWeight::SEMIBOLD)
                    .child(if self.exact.is_some() {
                        "Exact, as constructible numbers"
                    } else {
                        "Computing exactly\u{2026} (deep constructions can take long)"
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
                if self.replay.is_some() && !self.replay_labelled(Id(index)) {
                    return None;
                }
                let (sx, sy) = self.view.to_screen(*x, *y);
                Some(
                    div()
                        .absolute()
                        .left(px(sx as f32 + 9.0))
                        .top(px(sy as f32 - 24.0))
                        .text_sm()
                        .text_color(rgb(0x374151))
                        .child(match self.replay {
                            Some(_) => self.replay_name(Id(index)),
                            None => self.name(Id(index)),
                        }),
                )
            })
            .collect()
    }
}

impl Render for Board {
    fn render(&mut self, window: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let viewport = window.viewport_size();
        self.viewport = (
            f32::from(viewport.width) as f64,
            f32::from(viewport.height) as f64,
        );
        if !self.centered {
            self.view.origin = (
                f32::from(viewport.width) as f64 / 2.0,
                f32::from(viewport.height) as f64 / 2.0,
            );
            self.centered = true;
        }
        let scene = self.scene();
        let board = cx.entity();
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
                            move |_, _, window, _| {
                                scene.paint(window, width, height);
                                // Moves and releases are heard by the window,
                                // so a
                                // drag that ends over the panel or the toolbar
                                // still
                                // ends, and the point follows the mouse under
                                // them.
                                let moved = board.clone();
                                window.on_mouse_event(
                                    move |event: &MouseMoveEvent, phase, _, cx| {
                                        if phase == DispatchPhase::Capture {
                                            let (x, y) = position(event.position);
                                            moved.update(cx, |this, cx| {
                                                this.pointer_moved(x, y, cx)
                                            });
                                        }
                                    },
                                );
                                let released = board.clone();
                                window.on_mouse_event(move |event: &MouseUpEvent, phase, _, cx| {
                                    if phase == DispatchPhase::Capture
                                        && event.button == MouseButton::Left
                                    {
                                        released.update(cx, |this, cx| this.released(cx));
                                    }
                                });
                            },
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
                    .on_scroll(cx.listener(move |this, event: &ScrollEvent, _, cx| {
                        let delta = event.delta.pixel_delta(px(18.0));
                        let (x, y) = position(event.position);
                        if let Some(replay) = &mut this.replay {
                            replay.follow = false;
                        }
                        this.view.zoom_at(
                            x,
                            y,
                            (f32::from(delta.y) as f64 * 0.005).clamp(-0.25, 0.25).exp(),
                        );
                        cx.notify();
                    })),
            )
            .children(self.labels())
            .child(match self.replay {
                Some(_) => self.replay_bar(cx).into_any_element(),
                None => self.toolbar(cx).into_any_element(),
            })
            .child(match self.replay {
                Some(_) => self.replay_panel().into_any_element(),
                None => self.panel().into_any_element(),
            })
            .child(
                div()
                    .absolute()
                    .left(px(150.0))
                    .bottom(px(12.0))
                    .text_sm()
                    .text_color(rgb(0x4b5563))
                    .child(if self.replay.is_some() {
                        String::new()
                    } else {
                        status
                    }),
            )
    }
}
