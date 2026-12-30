//! A dynamic geometry board: points, lines, circles and their meetings.
//!
//! Dragging moves a rational point on a grid and redraws in `f64`. When the
//! mouse is released the whole construction is evaluated again over the real
//! algebraic numbers on a background thread, and the panel shows the exact
//! coordinates and equations.

mod board;
mod math_view;
mod scene;
mod tex_view;

use gpui::prelude::*;
use gpui::{App, Bounds, TitlebarOptions, WindowBounds, WindowOptions, px, size};
use gpui_platform::application;

use crate::board::Board;

fn main() {
    application().run(|cx: &mut App| {
        let bounds = Bounds::centered(None, size(px(1100.0), px(720.0)), cx);
        cx.open_window(
            WindowOptions {
                window_bounds: Some(WindowBounds::Windowed(bounds)),
                titlebar: Some(TitlebarOptions {
                    title: Some("eqn geometry".into()),
                    ..Default::default()
                }),
                ..Default::default()
            },
            |_, cx| {
                cx.new(|cx| {
                    let mut board = Board::demo();
                    board.compute_exact(cx);
                    board
                })
            },
        )
        .detach_and_log_err(cx);
        cx.on_window_closed(|cx, _| cx.quit()).detach();
        cx.activate(true);
    });
}
