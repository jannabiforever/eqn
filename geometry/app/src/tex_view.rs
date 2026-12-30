//! Formulas set the way TeX sets them: eqn's LaTeX goes through RaTeX, a
//! KaTeX-compatible layout engine, and the result is drawn with the KaTeX
//! fonts, so fractions, radicals and brackets get TeX's spacing, sizes and
//! stretching.
//!
//! RaTeX only produces a list of glyph, rule and path items in em units. This
//! module paints that list with gpui.

use std::collections::HashMap;
use std::sync::OnceLock;

use gpui::{
    AnyElement, Bounds, IntoElement, PathBuilder, Pixels, Point, Styled, Window, canvas, fill,
    point, px, rgb, size,
};
use ratex_font::{FontId, katex_ttf_glyph_char};
use ratex_layout::{LayoutOptions, layout, to_display_list, validate_layout};
use ratex_parser::parser::parse;
use ratex_types::display_item::{DisplayItem, DisplayList};
use ratex_types::path_command::PathCommand;
use ttf_parser::{Face, OutlineBuilder};

const INK: u32 = 0x111827;

/// The KaTeX fonts RaTeX's layout can ask for, by RaTeX's name for each.
///
/// The outlines are drawn directly instead of going through gpui's text
/// system. That way a face is never confused with another of its family, on
/// any platform, and each glyph sits exactly where the layout put it.
fn faces() -> &'static HashMap<&'static str, Face<'static>> {
    static FACES: OnceLock<HashMap<&'static str, Face<'static>>> = OnceLock::new();
    FACES.get_or_init(|| {
        const NAMES: [&str; 19] = [
            "AMS-Regular",
            "Caligraphic-Bold",
            "Caligraphic-Regular",
            "Fraktur-Bold",
            "Fraktur-Regular",
            "Main-Bold",
            "Main-BoldItalic",
            "Main-Italic",
            "Main-Regular",
            "Math-BoldItalic",
            "Math-Italic",
            "SansSerif-Bold",
            "SansSerif-Italic",
            "SansSerif-Regular",
            "Script-Regular",
            "Size1-Regular",
            "Size2-Regular",
            "Size3-Regular",
            "Size4-Regular",
        ];
        NAMES
            .iter()
            .filter_map(|name| {
                let bytes = ratex_katex_fonts::ttf_bytes(&format!("KaTeX_{name}.ttf"))?;
                let std::borrow::Cow::Borrowed(bytes) = bytes else {
                    return None;
                };
                Some((*name, Face::parse(bytes, 0).ok()?))
            })
            .collect()
    })
}

/// `latex` laid out as a display list, or `None` if RaTeX cannot parse it.
fn laid_out(latex: &str) -> Option<DisplayList> {
    let nodes = parse(latex).ok()?;
    let boxed = layout(&nodes, &LayoutOptions::default());
    validate_layout(&boxed).ok()?;
    Some(to_display_list(&boxed))
}

/// `latex` as an element whose em is `size` pixels, or `None` if it does not
/// parse.
pub fn formula(latex: &str, size: f32) -> Option<AnyElement> {
    let list = laid_out(latex)?;
    let width = px(list.width as f32 * size);
    let height = px((list.height + list.depth) as f32 * size);
    Some(
        canvas(
            |_, _, _| (),
            move |bounds, (), window, _| {
                for item in &list.items {
                    paint_item(item, bounds.origin, size, window);
                }
            },
        )
        .w(width)
        .h(height)
        .into_any_element(),
    )
}

fn paint_item(item: &DisplayItem, origin: Point<Pixels>, em: f32, window: &mut Window) {
    let at = |x: f64, y: f64| point(origin.x + px(x as f32 * em), origin.y + px(y as f32 * em));
    match item {
        DisplayItem::GlyphPath {
            x,
            y,
            scale,
            font: name,
            char_code,
            ..
        } => paint_glyph(name, *char_code, at(*x, *y), em * *scale as f32, window),
        DisplayItem::Line {
            x,
            y,
            width,
            thickness,
            ..
        } => {
            // A rule is centred on `y` and at least one device pixel thick.
            let thick = px((*thickness as f32 * em).max(1.0));
            let top = at(*x, *y).y - thick / 2.0;
            let bounds = Bounds::new(
                point(at(*x, *y).x, top),
                size(px(*width as f32 * em), thick),
            );
            window.paint_quad(fill(bounds, rgb(INK)));
        }
        DisplayItem::Rect {
            x,
            y,
            width,
            height,
            ..
        } => {
            let bounds = Bounds::new(
                at(*x, *y),
                size(px(*width as f32 * em), px(*height as f32 * em)),
            );
            window.paint_quad(fill(bounds, rgb(INK)));
        }
        DisplayItem::Path {
            x,
            y,
            commands,
            fill: filled,
            ..
        } => paint_path(commands, *filled, at(*x, *y), em, window),
    }
}

/// One glyph with its baseline origin at `at`, filled from its outline.
fn paint_glyph(name: &str, char_code: u32, at: Point<Pixels>, font_size: f32, window: &mut Window) {
    let id = FontId::parse(name).unwrap_or(FontId::MainRegular);
    let character = katex_ttf_glyph_char(id, char_code);
    let Some(face) = faces().get(id.as_str()) else {
        return;
    };
    let Some(glyph) = face.glyph_index(character) else {
        return;
    };
    let scale = font_size / f32::from(face.units_per_em());
    let mut outline = Outline {
        builder: PathBuilder::fill(),
        at,
        scale,
    };
    if face.outline_glyph(glyph, &mut outline).is_none() {
        return;
    }
    if let Ok(path) = outline.builder.build() {
        window.paint_path(path, rgb(INK));
    }
}

/// A glyph outline, in font units with y up, as a gpui path.
struct Outline {
    builder: PathBuilder,
    at: Point<Pixels>,
    scale: f32,
}

impl Outline {
    fn to(&self, x: f32, y: f32) -> Point<Pixels> {
        point(
            self.at.x + px(x * self.scale),
            self.at.y - px(y * self.scale),
        )
    }
}

impl OutlineBuilder for Outline {
    fn move_to(&mut self, x: f32, y: f32) {
        let to = self.to(x, y);
        self.builder.move_to(to);
    }

    fn line_to(&mut self, x: f32, y: f32) {
        let to = self.to(x, y);
        self.builder.line_to(to);
    }

    fn quad_to(&mut self, x1: f32, y1: f32, x: f32, y: f32) {
        let (control, to) = (self.to(x1, y1), self.to(x, y));
        self.builder.curve_to(to, control);
    }

    fn curve_to(&mut self, x1: f32, y1: f32, x2: f32, y2: f32, x: f32, y: f32) {
        let (a, b, to) = (self.to(x1, y1), self.to(x2, y2), self.to(x, y));
        self.builder.cubic_bezier_to(to, a, b);
    }

    fn close(&mut self) {
        self.builder.close();
    }
}

/// A radical sign or a large bracket drawn as outlines.
fn paint_path(
    commands: &[PathCommand],
    filled: bool,
    at: Point<Pixels>,
    em: f32,
    window: &mut Window,
) {
    let to = |x: f64, y: f64| point(at.x + px(x as f32 * em), at.y + px(y as f32 * em));
    let mut builder = if filled {
        PathBuilder::fill()
    } else {
        PathBuilder::stroke(px((em * 0.04).max(1.0)))
    };
    for command in commands {
        match *command {
            PathCommand::MoveTo { x, y } => builder.move_to(to(x, y)),
            PathCommand::LineTo { x, y } => builder.line_to(to(x, y)),
            PathCommand::QuadTo { x1, y1, x, y } => builder.curve_to(to(x, y), to(x1, y1)),
            PathCommand::CubicTo {
                x1,
                y1,
                x2,
                y2,
                x,
                y,
            } => builder.cubic_bezier_to(to(x, y), to(x1, y1), to(x2, y2)),
            PathCommand::Close => builder.close(),
        }
    }
    if let Ok(path) = builder.build() {
        window.paint_path(path, rgb(INK));
    }
}
