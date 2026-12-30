//! What is drawn: the grid, the curves and the points, in window pixels.

use geometry_core::shape::Shape;
use geometry_core::view::View;
use gpui::{Bounds, Hsla, PathBuilder, Pixels, Point, Window, fill, point, px, rgb, size};

/// How an object is drawn.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    /// A point the user can drag.
    FreePoint,
    /// A point that follows other objects.
    DependentPoint,
    /// A line or a circle.
    Curve,
}

/// An object, how to color it and how prominent it is.
#[derive(Clone, Debug)]
pub struct Item {
    pub shape: Shape<f64>,
    pub role: Role,
    pub hovered: bool,
    pub picked: bool,
}

/// A frame to paint.
#[derive(Clone, Debug)]
pub struct Scene {
    pub view: View,
    pub items: Vec<Item>,
}

const GRID: u32 = 0xe5e7eb;
const AXIS: u32 = 0x9ca3af;
const CURVE: u32 = 0x4338ca;
const FREE: u32 = 0x2563eb;
const DEPENDENT: u32 = 0x374151;
const PICKED: u32 = 0xf59e0b;

impl Item {
    fn color(&self) -> Hsla {
        let base = match self.role {
            Role::FreePoint => FREE,
            Role::DependentPoint => DEPENDENT,
            Role::Curve => CURVE,
        };
        rgb(if self.picked { PICKED } else { base }).into()
    }
}

impl Scene {
    /// Paints everything into `window`, which is `width` by `height` pixels.
    pub fn paint(&self, window: &mut Window, width: f32, height: f32) {
        self.paint_grid(window, width, height);
        for item in self.items.iter().filter(|i| i.role == Role::Curve) {
            self.paint_curve(window, item, width, height);
        }
        // Free points last, so a dependent point that lands on one does not
        // hide the handle.
        for role in [Role::DependentPoint, Role::FreePoint] {
            for item in self.items.iter().filter(|i| i.role == role) {
                self.paint_point(window, item);
            }
        }
    }

    fn paint_grid(&self, window: &mut Window, width: f32, height: f32) {
        let mut step = 1.0;
        for factor in [2.0, 2.5, 2.0].into_iter().cycle() {
            if self.view.scale * step >= 28.0 {
                break;
            }
            step *= factor;
        }
        let (left, top) = self.view.to_plane(0.0, 0.0);
        let (right, bottom) = self.view.to_plane(width as f64, height as f64);
        let (low_x, high_x) = (left.min(right), left.max(right));
        let (low_y, high_y) = (top.min(bottom), top.max(bottom));
        let mut k = (low_x / step).floor() as i64;
        while (k as f64) * step <= high_x {
            let (x, _) = self.view.to_screen(k as f64 * step, 0.0);
            let color = if k == 0 { AXIS } else { GRID };
            window.paint_quad(fill(
                Bounds::new(point(px(x as f32), px(0.0)), size(px(1.0), px(height))),
                rgb(color),
            ));
            k += 1;
        }
        let mut k = (low_y / step).floor() as i64;
        while (k as f64) * step <= high_y {
            let (_, y) = self.view.to_screen(0.0, k as f64 * step);
            let color = if k == 0 { AXIS } else { GRID };
            window.paint_quad(fill(
                Bounds::new(point(px(0.0), px(y as f32)), size(px(width), px(1.0))),
                rgb(color),
            ));
            k += 1;
        }
    }

    fn paint_curve(&self, window: &mut Window, item: &Item, width: f32, height: f32) {
        let mut builder = PathBuilder::stroke(px(if item.hovered || item.picked {
            3.0
        } else {
            2.0
        }));
        match &item.shape {
            Shape::Line { a, b, c } => {
                let normal2 = a * a + b * b;
                let (qx, qy) = self.view.to_plane(width as f64 / 2.0, height as f64 / 2.0);
                let t = (a * qx + b * qy + c) / normal2;
                let (fx, fy) = self.view.to_screen(qx - a * t, qy - b * t);
                let length = (a * a + b * b).sqrt();
                let (dx, dy) = (-b / length, -(a / length));
                let reach = (width + height) as f64;
                builder.move_to(screen_point(fx - dx * reach, fy - dy * reach));
                builder.line_to(screen_point(fx + dx * reach, fy + dy * reach));
            }
            Shape::Circle { cx, cy, r2 } => {
                let radius = r2.sqrt() * self.view.scale;
                if radius > 1.0e6 {
                    return;
                }
                let (sx, sy) = self.view.to_screen(*cx, *cy);
                let segments = (radius / 3.0).clamp(48.0, 720.0) as usize;
                for i in 0..=segments {
                    let angle = std::f64::consts::TAU * i as f64 / segments as f64;
                    let p = screen_point(sx + radius * angle.cos(), sy + radius * angle.sin());
                    if i == 0 {
                        builder.move_to(p);
                    } else {
                        builder.line_to(p);
                    }
                }
            }
            Shape::Point { .. } | Shape::Missing => return,
        }
        if let Ok(path) = builder.build() {
            window.paint_path(path, item.color());
        }
    }

    fn paint_point(&self, window: &mut Window, item: &Item) {
        let Shape::Point { x, y } = &item.shape else {
            return;
        };
        let (sx, sy) = self.view.to_screen(*x, *y);
        let radius = if item.hovered || item.picked {
            7.0
        } else {
            5.0
        };
        let bounds = Bounds::new(
            point(px((sx - radius) as f32), px((sy - radius) as f32)),
            size(px(2.0 * radius as f32), px(2.0 * radius as f32)),
        );
        window.paint_quad(gpui::quad(
            bounds,
            px(radius as f32),
            item.color(),
            px(1.5),
            rgb(0xffffff),
            gpui::BorderStyle::default(),
        ));
    }
}

fn screen_point(x: f64, y: f64) -> Point<Pixels> {
    point(px(x as f32), px(y as f32))
}
