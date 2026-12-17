"""The bird: one cartoon body, recoloured per species, with its letter on the chest.

EDIT: the drawing is all in Bird.__init__ (unscaled coordinates, body centred
at the origin, facing right). Nudge a number there and every bird in the talk
changes. Overall size is the `height` argument when a scene creates a bird.
"""

from manim import (
    BOLD,
    DOWN,
    UP,
    Circle,
    Dot,
    Ellipse,
    Line,
    ManimColor,
    Polygon,
    Rotate,
    Succession,
    Text,
    Transform,
    VGroup,
    interpolate_color,
)

from .theme import ANY_COL, BEAK, BEAK_DARK, FONT, OUTLINE


def _shade(color, amount=0.22):
    return interpolate_color(ManimColor(color), ManimColor("#000000"), amount)


def _is_dark(color):
    r, g, b = ManimColor(color).to_rgb()
    return 0.2126 * r + 0.7152 * g + 0.0722 * b < 0.45


class Bird(VGroup):
    """A bird facing right. `label` goes on its chest ("K", "M", "x", "NOT"...)."""

    def __init__(self, label="", color=ANY_COL, height=2.0, **kwargs):
        super().__init__(**kwargs)
        self.label = label
        self.bird_color = color
        wing_col = _shade(color)

        tail = Polygon(
            [-0.72, 0.14, 0], [-1.36, 0.56, 0], [-1.44, 0.14, 0],
            [-1.32, -0.18, 0], [-0.72, -0.12, 0],
        ).set_fill(wing_col, 1).set_stroke(OUTLINE, 2)
        legs = VGroup(
            Line([-0.22, -0.55, 0], [-0.28, -0.92, 0]),
            Line([-0.28, -0.92, 0], [-0.10, -0.94, 0]),
            Line([0.18, -0.57, 0], [0.20, -0.92, 0]),
            Line([0.20, -0.92, 0], [0.38, -0.94, 0]),
        ).set_stroke(BEAK_DARK, 5)
        body = Ellipse(width=1.7, height=1.25).set_fill(color, 1).set_stroke(OUTLINE, 2)
        wing = (
            Ellipse(width=0.9, height=0.46)
            .rotate(-0.35)
            .move_to([-0.36, 0.06, 0])
            .set_fill(wing_col, 1)
            .set_stroke(width=0)
        )
        head = Circle(radius=0.5).move_to([0.62, 0.58, 0])
        head.set_fill(color, 1).set_stroke(OUTLINE, 2)
        hc = head.get_center()
        eye = Circle(radius=0.15).move_to(hc + [0.13, 0.11, 0])
        eye.set_fill("#FFFFFF", 1).set_stroke(OUTLINE, 1.5)
        pupil = Circle(radius=0.07).move_to(eye.get_center() + [0.035, 0, 0])
        pupil.set_fill("#111111", 1).set_stroke(width=0)
        h = hc + [0.44, -0.06, 0]
        beak_top = Polygon(
            h + [-0.05, 0.13, 0], h + [0.40, -0.01, 0], h + [-0.05, -0.01, 0]
        ).set_fill(BEAK, 1).set_stroke(OUTLINE, 1.5)
        beak_bot = Polygon(
            h + [-0.05, -0.01, 0], h + [0.32, -0.03, 0], h + [-0.05, -0.13, 0]
        ).set_fill(BEAK_DARK, 1).set_stroke(OUTLINE, 1.5)
        hinge = Dot(h + [-0.03, -0.01, 0], radius=0.001).set_opacity(0)

        letter = VGroup()
        if label:
            letter = Text(
                label,
                font=FONT,
                weight=BOLD,
                color="#FFFFFF" if _is_dark(color) else "#1A1A1A",
            )
            letter.scale_to_fit_height(0.5 if len(label) == 1 else 0.34)
            if letter.width > 0.95:
                letter.scale_to_fit_width(0.95)
            letter.move_to([0.18, -0.16, 0])

        self.tail, self.legs, self.body, self.wing = tail, legs, body, wing
        self.head, self.eye, self.pupil = head, eye, pupil
        self.beak_top, self.beak_bot, self.hinge = beak_top, beak_bot, hinge
        self.letter = letter
        self.add(tail, legs, body, wing, head, eye, pupil, beak_top, beak_bot, hinge, letter)
        self.scale(height / 2.0, scale_stroke=True)
        self.facing = 1  # 1: beak to the right; -1: beak to the left

    # -- sizes -----------------------------------------------------------------
    def shrink_to(self, height):
        """Scale (strokes included) so the bird is `height` tall. Returns self."""
        return self.scale(height / self.height, scale_stroke=True)

    def mini(self, height):
        """A copy of this bird, `height` tall."""
        return self.copy().shrink_to(height)

    # -- little performances ---------------------------------------------------
    def speak(self, times=1, run_time=0.5):
        """Open and close the beak `times` times."""
        anims = []
        a = -0.55 * self.facing  # opening is clockwise only for a right-facing bird
        for _ in range(times):
            p = self.hinge.get_center()
            anims += [
                Rotate(self.beak_bot, angle=a, about_point=p, run_time=run_time / 2),
                Rotate(self.beak_bot, angle=-a, about_point=p, run_time=run_time / 2),
            ]
        return Succession(*anims)

    def turn_around(self):
        """Face the other way. The letter is flipped back so it still reads.
        Returns self. (Inside a Transform, set `facing` by hand afterwards.)"""
        self.flip(UP)
        if self.label:
            self.letter.flip(UP)
        self.facing = -self.facing
        return self

    def beak_tip(self):
        """The point a speech bubble's tail should touch."""
        return self.beak_top.get_right() if self.facing == 1 else self.beak_top.get_left()

    # (Targets are copies made now: `.animate` inside a Succession would
    # compute both targets from the starting state.)
    def blink(self, run_time=0.3):
        eye = VGroup(self.eye, self.pupil)
        shut = eye.copy().stretch(0.1, 1, about_point=eye.get_center())
        return Succession(
            Transform(eye, shut, run_time=run_time / 2),
            Transform(eye, eye.copy(), run_time=run_time / 2),
        )

    def hop(self, run_time=0.4):
        up = self.copy().shift(0.25 * self.height * UP)
        return Succession(
            Transform(self, up, run_time=run_time / 2),
            Transform(self, self.copy(), run_time=run_time / 2),
        )
