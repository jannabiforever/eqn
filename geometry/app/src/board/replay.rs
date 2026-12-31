//! Playing a construction back one step at a time.
//!
//! The whole construction is evaluated once. The replay only decides how
//! many of its objects are shown, which one is new, and which ones it was
//! made from, so stepping is instant even for hundreds of steps.

use std::time::Duration;

use geometry_core::construction::{Construction, Id, Object};
use geometry_core::heptadecagon::heptadecagon;
use geometry_core::shape::Shape;
use geometry_core::view::View;
use gpui::prelude::*;
use gpui::{Context, FontWeight, IntoElement, Task, div, px, rgb};

use super::{Board, Tool};

/// What the board was before the replay, to come back to.
struct Saved {
    construction: Construction,
    history: Vec<Construction>,
    view: View,
    tool: Tool,
}

/// A construction played back one object at a time.
pub struct Replay {
    /// One line of text per object.
    captions: Vec<String>,
    /// The index of the first object of each part, with its heading.
    phases: Vec<(usize, String)>,
    /// How many objects are shown, at least two.
    pub shown: usize,
    pub playing: bool,
    /// Whether the view follows what has been drawn, until the user pans or
    /// zooms.
    pub follow: bool,
    /// Tells a playing loop that a newer one has replaced it.
    play_id: u64,
    job: Option<Task<()>>,
    saved: Saved,
}

/// The short names of the parts, for the buttons.
const PART_NAMES: [&str; 4] = ["Cosine", "Circle", "Corners", "Polygon"];

impl Replay {
    /// The index of the part the shown objects end in.
    fn phase(&self) -> usize {
        self.phases
            .iter()
            .rposition(|(start, _)| *start < self.shown)
            .unwrap_or(0)
    }

    /// How long a step stays before the next one: the cosine has hundreds of
    /// small steps, the corners a few that each deserve a look.
    fn delay(&self) -> Duration {
        Duration::from_millis(if self.phase() == 0 { 60 } else { 450 })
    }
}

impl Board {
    /// Starts replaying the construction of the regular heptadecagon.
    pub fn start_heptadecagon(&mut self, cx: &mut Context<Self>) {
        let drawing = heptadecagon();
        let saved = Saved {
            construction: std::mem::replace(&mut self.construction, drawing.construction),
            history: std::mem::take(&mut self.history),
            view: self.view,
            tool: self.tool,
        };
        self.tool = Tool::Move;
        self.picks.clear();
        self.drag = None;
        self.hover = None;
        self.replay = Some(Replay {
            captions: drawing.captions,
            phases: drawing.phases,
            shown: 2,
            playing: false,
            follow: true,
            play_id: 0,
            job: None,
            saved,
        });
        self.refresh_floating();
        self.fit_replay();
        self.compute_exact(cx);
        cx.notify();
    }

    /// Leaves the replay and brings back the construction before it.
    fn close_replay(&mut self, cx: &mut Context<Self>) {
        let Some(replay) = self.replay.take() else {
            return;
        };
        let saved = replay.saved;
        self.construction = saved.construction;
        self.history = saved.history;
        self.view = saved.view;
        self.tool = saved.tool;
        self.picks.clear();
        self.drag = None;
        self.hover = None;
        self.refresh_floating();
        self.compute_exact(cx);
        cx.notify();
    }

    /// Shows the first `shown` objects.
    fn show(&mut self, shown: usize, cx: &mut Context<Self>) {
        let total = self.construction.len();
        let Some(replay) = &mut self.replay else {
            return;
        };
        replay.shown = shown.clamp(2, total);
        if replay.shown == total {
            replay.playing = false;
        }
        if replay.follow {
            self.fit_replay();
        }
        cx.notify();
    }

    fn step(&mut self, delta: isize, cx: &mut Context<Self>) {
        if let Some(replay) = &mut self.replay {
            // Looking at a step closely is what stepping by hand is for.
            replay.playing = false;
            replay.follow = true;
            let shown = replay.shown.saturating_add_signed(delta);
            self.show(shown, cx);
        }
    }

    /// Plays on from here, or stops.
    fn toggle_play(&mut self, cx: &mut Context<Self>) {
        let total = self.construction.len();
        let Some(replay) = &mut self.replay else {
            return;
        };
        if replay.playing {
            replay.playing = false;
            cx.notify();
            return;
        }
        if replay.shown >= total {
            replay.shown = 2;
        }
        replay.playing = true;
        replay.follow = true;
        replay.play_id += 1;
        let id = replay.play_id;
        replay.job = Some(cx.spawn(async move |this, cx| {
            loop {
                let delay = this
                    .update(cx, |this, _| {
                        this.replay
                            .as_ref()
                            .filter(|r| r.playing && r.play_id == id)
                            .map(Replay::delay)
                    })
                    .ok()
                    .flatten();
                let Some(delay) = delay else {
                    break;
                };
                cx.background_executor().timer(delay).await;
                let go_on = this
                    .update(cx, |this, cx| {
                        let Some(replay) = &this.replay else {
                            return false;
                        };
                        if !replay.playing || replay.play_id != id {
                            return false;
                        }
                        let shown = replay.shown + 1;
                        this.show(shown, cx);
                        this.replay.as_ref().is_some_and(|r| r.playing)
                    })
                    .unwrap_or(false);
                if !go_on {
                    break;
                }
            }
        }));
        cx.notify();
    }

    /// Jumps to the end of the part `phase`.
    fn show_part(&mut self, phase: usize, cx: &mut Context<Self>) {
        let total = self.construction.len();
        let Some(replay) = &mut self.replay else {
            return;
        };
        replay.playing = false;
        replay.follow = true;
        let end = replay
            .phases
            .get(phase + 1)
            .map_or(total, |(start, _)| *start);
        self.show(end, cx);
    }

    /// Fits the view to the unit circle and the points shown near it, so the
    /// picture grows as the construction does. Points far from the origin
    /// stay off screen, where their step is still described in the panel.
    fn fit_replay(&mut self) {
        let Some(replay) = &self.replay else {
            return;
        };
        // After the cosine only the unit circle and what is drawn on it count.
        let from = if replay.phase() >= 1 {
            replay.phases[1].0
        } else {
            0
        };
        let (mut low, mut high) = ((-1.2_f64, -1.2_f64), (1.2_f64, 1.2_f64));
        for shape in &self.floating[from..replay.shown] {
            if let Shape::Point { x, y } = shape
                && x.hypot(*y) <= 6.0
            {
                low = (low.0.min(*x), low.1.min(*y));
                high = (high.0.max(*x), high.1.max(*y));
            }
        }
        let (width, height) = self.viewport;
        // The panel is on the right and the controls at the bottom.
        let (left, right, top, bottom) = (
            24.0,
            (width - 410.0).max(200.0),
            24.0,
            (height - 90.0).max(200.0),
        );
        let scale = ((right - left) / (high.0 - low.0))
            .min((bottom - top) / (high.1 - low.1))
            .clamp(4.0, 4000.0);
        self.view = View {
            origin: (
                (left + right) / 2.0 - (low.0 + high.0) / 2.0 * scale,
                (top + bottom) / 2.0 + (low.1 + high.1) / 2.0 * scale,
            ),
            scale,
        };
    }

    /// Whether `id` is the object the replay just drew.
    pub(super) fn replay_current(&self, id: Id) -> bool {
        self.replay
            .as_ref()
            .is_some_and(|replay| id.0 + 1 == replay.shown)
    }

    /// How strongly `id` is drawn: fully for the new object, the ones it was
    /// made from and the polygon, faintly for the rest, and fainter still for
    /// the construction of the cosine once the circle is being drawn.
    pub(super) fn replay_opacity(&self, id: Id) -> f32 {
        let Some(replay) = &self.replay else {
            return 1.0;
        };
        let current = Id(replay.shown - 1);
        let used = self
            .construction
            .get(current)
            .is_some_and(|object| object.dependencies().contains(&id));
        if id == current
            || used
            || matches!(self.construction.get(id), Some(Object::Polygon { .. }))
        {
            return 1.0;
        }
        match replay.phases.get(1) {
            Some((start, _)) if replay.phase() >= 1 && id.0 < *start => 0.1,
            _ => 0.24,
        }
    }

    /// Whether a point gets a name on the board: the new one and the ones it
    /// was made from.
    pub(super) fn replay_labelled(&self, id: Id) -> bool {
        self.replay_current(id) || self.replay_opacity(id) >= 1.0
    }

    /// The name of `id` in the instructions: `P4`, `L3`, `C5`.
    pub(super) fn replay_name(&self, id: Id) -> String {
        match self.construction.get(id) {
            Some(Object::Line { .. } | Object::Perpendicular { .. }) => format!("L{}", id.0),
            Some(Object::Circle { .. }) => format!("C{}", id.0),
            Some(Object::Polygon { .. }) => "polygon".to_owned(),
            _ => format!("P{}", id.0),
        }
    }

    /// The controls along the bottom of the window.
    pub(super) fn replay_bar(&self, cx: &mut Context<Self>) -> impl IntoElement {
        let (playing, phase) = self
            .replay
            .as_ref()
            .map_or((false, 0), |replay| (replay.playing, replay.phase()));
        let total = self.construction.len();
        let shown = self.replay.as_ref().map_or(0, |replay| replay.shown);
        let mut bar = div()
            .occlude()
            .absolute()
            .bottom(px(12.0))
            .left(px(12.0))
            .flex()
            .gap_1()
            .p_1()
            .rounded_lg()
            .border_1()
            .border_color(rgb(0xd1d5db))
            .bg(rgb(0xffffff))
            .child(self.button("Start", false, shown > 2, cx, move |this, cx| {
                this.step(-(total as isize), cx)
            }))
            .child(self.button("Back", false, shown > 2, cx, |this, cx| this.step(-1, cx)))
            .child(self.button(
                if playing { "Pause" } else { "Play" },
                playing,
                true,
                cx,
                |this, cx| this.toggle_play(cx),
            ))
            .child(self.button("Next", false, shown < total, cx, |this, cx| {
                this.step(1, cx)
            }))
            .child(div().w(px(1.0)).bg(rgb(0xd1d5db)));
        for (index, name) in PART_NAMES.into_iter().enumerate() {
            bar = bar.child(
                self.button(name, phase == index, true, cx, move |this, cx| {
                    this.show_part(index, cx)
                }),
            );
        }
        bar.child(div().w(px(1.0)).bg(rgb(0xd1d5db)))
            .child(self.button("Close", false, true, cx, |this, cx| this.close_replay(cx)))
    }

    /// What the current step is: the part, the number, the instruction and
    /// what the new object is.
    pub(super) fn replay_panel(&self) -> impl IntoElement {
        let mut panel = div()
            .occlude()
            .id("replay")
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
            .bg(rgb(0xffffff));
        let Some(replay) = &self.replay else {
            return panel;
        };
        let current = Id(replay.shown - 1);
        let heading = replay
            .phases
            .get(replay.phase())
            .map_or("", |(_, heading)| heading.as_str());
        panel = panel
            .child(
                div()
                    .font_weight(FontWeight::SEMIBOLD)
                    .child(heading.to_owned()),
            )
            .child(div().text_sm().text_color(rgb(0x6b7280)).child(format!(
                "Step {} of {}",
                replay.shown,
                self.construction.len()
            )))
            .child(
                div()
                    .text_color(rgb(0xb45309))
                    .child(replay.captions[current.0].clone()),
            );
        if self.construction.get(current).is_some_and(Object::is_point) {
            let (row, _) = self.row_named(current, self.replay_name(current));
            panel = panel.child(row);
            if let Some(Shape::Point { x, y }) = self.floating.get(current.0)
                && x.hypot(*y) > 6.0
            {
                panel = panel.child(
                    div()
                        .text_sm()
                        .text_color(rgb(0x6b7280))
                        .child("This point is far from the circle, off the picture."),
                );
            }
        }
        panel
    }
}
