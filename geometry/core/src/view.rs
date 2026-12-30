//! Between the plane of a construction and the pixels of a window.

use eqn_algebra::number::Q;

use crate::scalar::ratio;
use crate::shape::Shape;

/// A window onto the plane: where the origin is on screen and how many
/// pixels a unit is. Screen `y` grows downward, plane `y` upward.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct View {
    /// The screen position of the plane's origin.
    pub origin: (f64, f64),
    /// Pixels per unit.
    pub scale: f64,
}

/// The least spacing in pixels between the rational points a drag can land
/// on.
const SNAP_SPACING: f64 = 12.0;

/// The finest grid, as a denominator.
const MAX_DENOMINATOR: i64 = 64;

impl View {
    /// The plane position of the screen position `(x, y)`.
    pub fn to_plane(&self, x: f64, y: f64) -> (f64, f64) {
        (
            (x - self.origin.0) / self.scale,
            (self.origin.1 - y) / self.scale,
        )
    }

    /// The screen position of the plane position `(x, y)`.
    pub fn to_screen(&self, x: f64, y: f64) -> (f64, f64) {
        (
            self.origin.0 + x * self.scale,
            self.origin.1 - y * self.scale,
        )
    }

    /// Moves the picture by `(dx, dy)` pixels.
    pub fn pan(&mut self, dx: f64, dy: f64) {
        self.origin = (self.origin.0 + dx, self.origin.1 + dy);
    }

    /// Multiplies the scale by `factor` and keeps the plane position under
    /// the screen position `(x, y)` where it is. The scale stays within
    /// `[4, 4000]` pixels per unit.
    pub fn zoom_at(&mut self, x: f64, y: f64, factor: f64) {
        let (px, py) = self.to_plane(x, y);
        self.scale = (self.scale * factor).clamp(4.0, 4000.0);
        let (sx, sy) = self.to_screen(px, py);
        self.pan(x - sx, y - sy);
    }

    /// The coarsest power-of-two grid whose cells are at least
    /// [`SNAP_SPACING`] pixels wide, as a denominator: 1 at a small scale, up
    /// to 64 when zoomed in.
    pub fn snap_denominator(&self) -> i64 {
        let mut denominator = 1;
        while denominator < MAX_DENOMINATOR
            && self.scale / (denominator as f64) >= SNAP_SPACING * 2.0
        {
            denominator *= 2;
        }
        denominator
    }

    /// The rational point of the grid nearest to the screen position
    /// `(x, y)`.
    pub fn snapped(&self, x: f64, y: f64) -> (Q, Q) {
        let (px, py) = self.to_plane(x, y);
        let d = self.snap_denominator();
        let round = |v: f64| (v * d as f64).round() as i64;
        (ratio(round(px), d), ratio(round(py), d))
    }
}

impl Shape<f64> {
    /// How far in pixels the screen position `(x, y)` is from this shape, or
    /// `None` for a missing shape.
    pub fn distance_in_pixels(&self, view: &View, x: f64, y: f64) -> Option<f64> {
        let (px, py) = view.to_plane(x, y);
        let plane = match self {
            Self::Point { x: sx, y: sy } => ((px - sx).powi(2) + (py - sy).powi(2)).sqrt(),
            Self::Line { a, b, c } => (a * px + b * py + c).abs() / a.hypot(*b),
            Self::Circle { cx, cy, r2 } => {
                (((px - cx).powi(2) + (py - cy).powi(2)).sqrt() - r2.sqrt()).abs()
            }
            Self::Segment { from, to } => {
                let (dx, dy) = (to.0 - from.0, to.1 - from.1);
                let length2 = dx * dx + dy * dy;
                let t = (((px - from.0) * dx + (py - from.1) * dy) / length2).clamp(0.0, 1.0);
                (px - (from.0 + t * dx)).hypot(py - (from.1 + t * dy))
            }
            // A polygon is not picked; its corners and edges are.
            Self::Polygon { .. } | Self::Missing => return None,
        };
        Some(plane * view.scale)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const VIEW: View = View {
        origin: (100.0, 200.0),
        scale: 50.0,
    };

    #[test]
    fn the_screen_and_the_plane_are_inverse() {
        let (sx, sy) = VIEW.to_screen(1.5, -2.0);
        assert_eq!((sx, sy), (175.0, 300.0));
        assert_eq!(VIEW.to_plane(sx, sy), (1.5, -2.0));
    }

    #[test]
    fn zooming_keeps_the_point_under_the_cursor() {
        let mut view = VIEW;
        let before = view.to_plane(320.0, 140.0);
        view.zoom_at(320.0, 140.0, 1.7);
        let after = view.to_plane(320.0, 140.0);
        assert!((before.0 - after.0).abs() < 1e-9 && (before.1 - after.1).abs() < 1e-9);
        assert!((view.scale - 85.0).abs() < 1e-9);
    }

    #[test]
    fn the_grid_gets_finer_as_the_view_zooms_in() {
        let at = |scale| View { scale, ..VIEW }.snap_denominator();
        assert_eq!((at(20.0), at(50.0), at(100.0), at(400.0)), (1, 4, 8, 32));
        assert_eq!(at(4000.0), 64);
    }

    #[test]
    fn a_drag_lands_on_the_nearest_grid_point() {
        // 50 px per unit gives halves: the plane point (0.74, -0.2) rounds to
        // (1/2, 0).
        let (sx, sy) = VIEW.to_screen(0.74, -0.2);
        let (x, y) = VIEW.snapped(sx, sy);
        assert_eq!((x, y), (ratio(3, 4), ratio(-1, 4)));
    }

    #[test]
    fn a_point_is_near_a_line_through_it_and_far_from_a_parallel_one() {
        let line = Shape::Line {
            a: 1.0,
            b: -1.0,
            c: 0.0,
        };
        let (sx, sy) = VIEW.to_screen(2.0, 2.0);
        assert!(line.distance_in_pixels(&VIEW, sx, sy).unwrap() < 1e-9);
        let (sx, sy) = VIEW.to_screen(2.0, 1.0);
        let distance = line.distance_in_pixels(&VIEW, sx, sy).unwrap();
        assert!((distance - 50.0 / 2f64.sqrt()).abs() < 1e-9);
    }

    #[test]
    fn a_missing_shape_has_no_distance() {
        assert!(
            Shape::<f64>::Missing
                .distance_in_pixels(&VIEW, 0.0, 0.0)
                .is_none()
        );
    }
}
