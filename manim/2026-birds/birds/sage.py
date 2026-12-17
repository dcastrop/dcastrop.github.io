"""Feeding the box D to itself: the one animation Parts 3 and 4 share.

    D(y) = X(y(y)),  so  D(D) = X(D(D)).  Call D(D) "s": then s = X(s).

EDIT: `speed` > 1 plays it faster (Part 4 reuses it at speed 2, since the
audience has seen it once). Run times are the numbers divided by `speed`.
"""

from manim import (
    DOWN,
    LEFT,
    RIGHT,
    UP,
    FadeIn,
    FadeOut,
    ReplacementTransform,
    TransformFromCopy,
    VGroup,
    Write,
)

from .theme import BOX_COL, FG
from .ui import F, T, boxed, pair


def sage_formula(x_name, x_color, size=44):
    """'D(D) = X(D(D))' with the two D(D)'s as slices (Text drops spaces)."""
    eq = F(f"D(D) = {x_name}(D(D))", {"D": BOX_COL, x_name: x_color}, size=size)
    n = len(x_name)
    return eq, eq[0:4], eq[6 + n : 10 + n]


def feed_itself(scene, box, x_name, x_color, speed=1.0, top=3.2):
    """Play: D goes into D, M copies it, X gets the copy. Leaves on screen the
    box and the formula 'D(D) = X(D(D))' at y = `top`; returns the formula and
    the output picture (so the scene can move or remove them)."""

    def rt(t):
        return t / speed

    start = F("D(D)", {"D": BOX_COL}, size=44).move_to([0, top, 0])
    token = box.token(0.55).next_to(box.a_in.get_start(), UP, buff=0.12)
    scene.play(FadeIn(token, shift=0.3 * DOWN), Write(start), run_time=rt(0.8))

    # D goes in, and M copies it: out comes D(D)
    scene.play(token.animate.move_to(box.m.body.get_center()).set_opacity(0.0), run_time=rt(0.8))
    scene.play(box.m.speak(times=1, run_time=rt(0.5)))
    a = box.token(0.42)
    b = box.token(0.42)
    copied = pair(a, b, size=36).next_to(box.a_mid, UP, buff=0.12)
    scene.play(
        TransformFromCopy(box.m.body, copied),
        run_time=rt(0.7),
    )
    scene.remove(token)

    # ... and hands it to X: out comes X(D(D))
    scene.play(copied.animate.move_to(box.x.body.get_center()).set_opacity(0.0), run_time=rt(0.8))
    scene.play(box.x.speak(times=1, run_time=rt(0.5)))
    xl = T(f"{x_name}(", size=36, color=x_color)
    rp = T(")", size=36, color=FG)
    out_pair = pair(box.token(0.42), box.token(0.42), size=36)
    out = VGroup(xl, out_pair, rp).arrange(RIGHT, buff=0.06)
    out.next_to(box.a_out, RIGHT, buff=0.15)
    if out.get_right()[0] > 6.9:
        out.shift((out.get_right()[0] - 6.9) * LEFT + 0.6 * UP)
    scene.play(TransformFromCopy(box.x.body, out), run_time=rt(0.7))
    scene.remove(copied)

    eq, left, inner = sage_formula(x_name, x_color)
    eq.move_to([0, top, 0])
    scene.play(ReplacementTransform(start, eq[0:4]), FadeIn(eq[4:], shift=0.2 * LEFT), run_time=rt(0.8))
    return eq, left, inner, out


def same_box(scene, eq, left, inner, speed=1.0):
    """Highlight that the D(D) inside is the D(D) we started with."""
    r1, r2 = boxed(left), boxed(inner)
    scene.play(FadeIn(r1), FadeIn(r2), run_time=0.6 / speed)
    return VGroup(r1, r2)


def call_it(x_name, x_color, s="s", size=44):
    """'s = X(s)'."""
    return F(f"{s} = {x_name}({s})", {x_name: x_color}, size=size)


__all__ = ["sage_formula", "feed_itself", "same_box", "call_it"]
