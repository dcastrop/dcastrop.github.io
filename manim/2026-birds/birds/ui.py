"""Shared pieces: text, slots, speech bubbles, the field guide, cards, icons,
and the sage box D used in Parts 3 and 4.

EDIT: sizes and spacing of these pieces live here; scenes only place them.
"""

from manim import (
    BOLD,
    DL,
    DOWN,
    LEFT,
    ORIGIN,
    RIGHT,
    UL,
    UP,
    UR,
    Arc,
    Arrow,
    Circle,
    Code,
    Create,
    DashedVMobject,
    FadeOut,
    Line,
    Polygon,
    Rectangle,
    RoundedRectangle,
    Square,
    Succession,
    SurroundingRectangle,
    Text,
    Union,
    VGroup,
    always_redraw,
)

from .bird import Bird
from .theme import (
    BOX_COL,
    CAPTION,
    FAINT,
    FG,
    FONT,
    M_COL,
    MONO,
    MUTED,
    NOT_COL,
    PANEL,
    SMALL,
)


# -- text ----------------------------------------------------------------------
def T(text, size=CAPTION, color=FG, weight="NORMAL", **kwargs):
    """Plain text in the talk's font."""
    return Text(text, font=FONT, font_size=size, color=color, weight=weight, **kwargs)


def F(text, colors=None, size=40, **kwargs):
    """A formula in function notation, e.g. F("K(x)(y) = x", {"K": K_COL}).
    Every occurrence of each key is coloured."""
    return Text(text, font=FONT, font_size=size, color=FG, t2c=colors or {}, **kwargs)


def caption(text, size=CAPTION, color=FG):
    return T(text, size=size, color=color).to_edge(DOWN, buff=0.45)


# -- slots and machines --------------------------------------------------------
class Slot(RoundedRectangle):
    """An empty input slot under a bird."""

    def __init__(self, width=1.2, height=1.0, **kwargs):
        super().__init__(corner_radius=0.18, width=width, height=height, **kwargs)
        self.set_stroke(MUTED, 3).set_fill(PANEL, 0.6)

    def lit(self):
        """A glowing copy (to Transform into, for 'waiting for input')."""
        return self.copy().set_stroke(BOX_COL, 6)


def slots_under(bird, n, gap=0.3):
    """A row of n slots centred under `bird`."""
    row = VGroup(*[Slot() for _ in range(n)]).arrange(RIGHT, buff=0.3)
    row.next_to(bird, DOWN, buff=gap)
    return row


def into_slot(mob, slot, fill=0.78):
    """A copy of `mob` sized and placed to sit in `slot` (Transform into it)."""
    target = mob.copy()
    f = min(fill * slot.height / mob.height, fill * slot.width / mob.width)
    target.scale(f, scale_stroke=True)
    return target.move_to(slot)


# -- speech bubbles ------------------------------------------------------------
def bubble(content, tip, buff=0.3):
    """A speech bubble around `content` (already placed), its tail at point `tip`."""
    box = RoundedRectangle(
        corner_radius=0.25,
        width=content.width + 2 * buff,
        height=content.height + 2 * buff,
    ).move_to(content)
    # tail from the side of the box nearest the tip
    c = box.get_center()
    if tip[1] < box.get_bottom()[1]:
        # speaker below: tail from the bottom edge, near the speaker
        bx = min(max(tip[0], box.get_left()[0] + 0.4), box.get_right()[0] - 0.4)
        by = box.get_bottom()[1]
        tail = Polygon([bx - 0.18, by, 0], [bx + 0.18, by, 0], tip)
    else:
        side = LEFT if tip[0] < c[0] else RIGHT
        edge = box.get_edge_center(side)
        base_y = min(c[1] - 0.05, edge[1])
        tail = Polygon(
            [edge[0], base_y + 0.18, 0],
            [edge[0], base_y - 0.18, 0],
            tip,
        )
    shape = Union(box, tail).set_fill(PANEL, 1).set_stroke(FG, 2)
    return VGroup(shape, content)


# -- the field guide (top-right corner) -----------------------------------------
GUIDE = {
    # EDIT: the line shown for each bird in the field guide
    "K": "K(x)(y) = x",
    "M": "M(x) = x(x)",
    "D": "D(D) = X(D(D))",
}


class FieldGuide(VGroup):
    """The card of birds met so far. `entries`: list of (label, colour, key)."""

    def __init__(self, entries, **kwargs):
        super().__init__(**kwargs)
        self.entries = list(entries)
        title = T("Field guide", size=22, color=MUTED)
        rows = VGroup()
        for label, color, key in self.entries:
            if key == "D":
                icon = sage_icon().scale_to_fit_height(0.42)
            else:
                icon = Bird(label, color).shrink_to(0.5)
            rows.add(VGroup(icon, T(GUIDE[key], size=24)).arrange(RIGHT, buff=0.2))
        rows.arrange(DOWN, aligned_edge=LEFT, buff=0.15)
        body = VGroup(title, rows).arrange(DOWN, aligned_edge=LEFT, buff=0.15)
        bg = RoundedRectangle(
            corner_radius=0.15, width=max(body.width + 0.4, 2.6), height=body.height + 0.35
        ).set_fill(PANEL, 0.85).set_stroke(FAINT, 1.5)
        bg.move_to(body)
        self.add(bg, body)
        self.to_corner(UR, buff=0.25)

    def plus(self, entry):
        return FieldGuide(self.entries + [entry])


# -- cards ---------------------------------------------------------------------
def hands_up(question, options=()):
    """'Hands up!' card: a question and optional answers A, B, C."""
    head = T("Hands up!", size=44, color=BOX_COL, weight=BOLD)
    q = T(question, size=40)
    parts = [head, q]
    if options:
        opts = VGroup(
            *[T(f"{'ABC'[i]})  {o}", size=36) for i, o in enumerate(options)]
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.22)
        parts.append(opts)
    card = VGroup(*parts).arrange(DOWN, buff=0.4)
    bg = RoundedRectangle(
        corner_radius=0.3, width=card.width + 1.0, height=card.height + 0.8
    ).set_fill(PANEL, 0.95).set_stroke(BOX_COL, 3).move_to(card)
    return VGroup(bg, card)


def code_card(src, size=30):
    """Python in a window, monospace."""
    return Code(
        code_string=src,
        language="python",
        formatter_style="monokai",
        add_line_numbers=False,
        background="window",
        paragraph_config={"font": MONO, "font_size": size},
    )


def error_text(text, size=28):
    return Text(text, font=MONO, font_size=size, color=NOT_COL)


# -- icons ---------------------------------------------------------------------
def tick(size=0.6, color=FG):
    t = VGroup(
        Line([-0.5, 0.0, 0], [-0.15, -0.38, 0]),
        Line([-0.15, -0.38, 0], [0.55, 0.45, 0]),
    ).set_stroke(color, 10)
    return t.scale_to_fit_height(size)


def cross(size=0.6, color=NOT_COL):
    c = VGroup(
        Line([-0.4, -0.4, 0], [0.4, 0.4, 0]),
        Line([-0.4, 0.4, 0], [0.4, -0.4, 0]),
    ).set_stroke(color, 10)
    return c.scale_to_fit_height(size)


def padlock(size=0.7, color=FG):
    body = RoundedRectangle(corner_radius=0.08, width=0.8, height=0.6)
    body.set_fill(color, 1).set_stroke(width=0)
    shackle = Arc(radius=0.27, start_angle=0, angle=3.14159).set_stroke(color, 9)
    shackle.next_to(body, UP, buff=-0.02)
    hole = Circle(radius=0.07).set_fill(PANEL, 1).set_stroke(width=0).move_to(body)
    return VGroup(shackle, body, hole).scale_to_fit_height(size)


def magnifier(size=1.0, color=FG):
    glass = Circle(radius=0.35).set_stroke(color, 7).set_fill(FG, 0.08)
    handle = Line(glass.point_at_angle(-0.8), glass.point_at_angle(-0.8) + [0.38, -0.38, 0])
    handle.set_stroke(color, 11)
    return VGroup(glass, handle).scale_to_fit_height(size)


def qr_code(url, size=2.6):
    """A QR code built from squares (dark on white, as scanners expect)."""
    import qrcode

    qr = qrcode.QRCode(border=2, error_correction=qrcode.constants.ERROR_CORRECT_M)
    qr.add_data(url)
    qr.make(fit=True)
    m = qr.get_matrix()
    n = len(m)
    cells = VGroup()
    for i, row in enumerate(m):
        for j, on in enumerate(row):
            if on:
                s = Square(side_length=1.0).set_fill("#000000", 1).set_stroke(width=0)
                s.move_to([j - n / 2 + 0.5, n / 2 - i - 0.5, 0])
                cells.add(s)
    bg = Square(side_length=n).set_fill("#FFFFFF", 1).set_stroke(width=0)
    return VGroup(bg, cells).scale_to_fit_height(size)


# -- the sage box D ---------------------------------------------------------------
def sage_icon():
    """A small picture of the box (for the field guide and as a token)."""
    frame = RoundedRectangle(corner_radius=0.25, width=2.4, height=1.3)
    frame.set_stroke(BOX_COL, 5).set_fill(PANEL, 1)
    d = T("D", size=56, color=BOX_COL, weight=BOLD).move_to(frame)
    return VGroup(frame, d)


class SageBox(VGroup):
    """The box D: whatever goes in is copied by M, and the copy is handed to X.
    D(y) = X(y(y)). Feeding D to itself gives D(D) = X(D(D))."""

    def __init__(self, x_bird, width=6.2, height=2.8, **kwargs):
        super().__init__(**kwargs)
        frame = DashedVMobject(
            RoundedRectangle(corner_radius=0.35, width=width, height=height),
            num_dashes=60,
            dashed_ratio=0.6,
        ).set_stroke(BOX_COL, 5)
        name = T("D", size=56, color=BOX_COL, weight=BOLD)
        name.move_to(frame.get_corner(UL) + [0.5, -0.5, 0])
        m = Bird("M", M_COL, height=1.35).move_to(frame.get_center() + 1.55 * LEFT)
        x = x_bird.copy().shrink_to(1.35).move_to(frame.get_center() + 1.85 * RIGHT)
        left = frame.get_left()
        right = frame.get_right()
        a_in = Arrow(left + 1.4 * LEFT, m.get_left() + 0.05 * LEFT, buff=0.1, color=FG)
        a_mid = Arrow(m.get_right(), x.get_left(), buff=0.15, color=FG)
        a_out = Arrow(x.get_right(), right + 0.9 * RIGHT, buff=0.1, color=FG)
        self.frame, self.name, self.m, self.x = frame, name, m, x
        self.a_in, self.a_mid, self.a_out = a_in, a_mid, a_out
        self.add(frame, name, a_in, m, a_mid, x, a_out)

    def token(self, height=0.6):
        t = sage_icon()
        return t.scale_to_fit_height(height)


def pair(f, arg, size=40):
    """The picture of f(arg): f, then arg in round brackets, side by side."""
    lp = T("(", size=size)
    rp = T(")", size=size)
    return VGroup(f, lp, arg, rp).arrange(RIGHT, buff=0.06)


def boxed(mob, color=BOX_COL, buff=0.12):
    return SurroundingRectangle(mob, color=color, buff=buff, corner_radius=0.08, stroke_width=4)


def flash_box(mob, color=BOX_COL, run_time=1.2):
    """Draw a box round `mob`, then fade it (leaves nothing behind, unlike Circumscribe)."""
    r = boxed(mob, color=color, buff=0.15)
    return Succession(Create(r, run_time=run_time / 2), FadeOut(r, run_time=run_time / 2))


def counter(label, value_tracker, size=48):
    """A label above a number that follows `value_tracker` (with thousands commas)."""
    lab = T(label, size=28, color=MUTED)
    num = always_redraw(
        lambda: T(f"{int(round(value_tracker.get_value())):,}", size=size).next_to(
            lab, DOWN, buff=0.1, aligned_edge=LEFT
        )
    )
    return VGroup(lab, num)


__all__ = [
    "T", "F", "caption", "Slot", "slots_under", "into_slot", "bubble",
    "FieldGuide", "hands_up", "code_card", "error_text", "tick", "cross",
    "padlock", "magnifier", "qr_code", "sage_icon", "SageBox", "pair", "boxed",
    "flash_box", "counter",
    # re-exported for convenience
    "Rectangle", "ORIGIN", "DL", "UR",
]
