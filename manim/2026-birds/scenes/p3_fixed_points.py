"""Part 3, fixed points (10:00-16:00): CosCalculator, NoFixedPoint, SageBird.

EDIT (how to change this part):
  - CosCalculator: SLOW_PRESSES are shown one at a time (one second each);
    FAST_TIMES is the speed-up for the rest (one entry per press). The values
    are computed, not typed: 0 -> 1 -> 0.540302 -> ... -> 0.739085 (stable
    from press 36). ZOOM is how far the camera zooms into the crossing
    (smaller = closer); set it to None to skip the zoom.
  - The degrees part is the last beat of CosCalculator; delete that block to
    drop it.
  - SageBird: the fixed-point story is `d_hears_d` in birds/talking.py (Part
    4 replays it); its bubble positions are there too. The notes= lists say
    where it stops for a click.
  - Re-render one scene: make one S=CosCalculator, then make present.
"""

import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from birds import *  # noqa: E402,F403

GUIDE_KM = [("K", K_COL, "K"), ("M", M_COL, "M")]

SLOW_PRESSES = 4  # EDIT: presses 2-5, one at a time
FAST_TIMES = [0.6, 0.5, 0.4, 0.33, 0.27, 0.22, 0.18, 0.15, 0.12, 0.1] + [0.07] * 25  # EDIT: presses 6-40
ZOOM = 0.22  # EDIT: None to skip the zoom

LCD = "#C5D3B0"
LCD_INK = "#1B2414"


class Calculator(VGroup):
    """A calculator with a display, a mode (RAD/DEG) and a big cos key."""

    def __init__(self, **kwargs):
        super().__init__(**kwargs)
        body = RoundedRectangle(corner_radius=0.3, width=3.3, height=5.6)
        body.set_fill("#2F3437", 1).set_stroke("#5A5F63", 2)
        screen = RoundedRectangle(corner_radius=0.08, width=2.8, height=1.15)
        screen.set_fill(LCD, 1).set_stroke(LCD_INK, 1.5)
        screen.align_to(body, UP).shift(0.3 * DOWN)
        self.screen = screen
        self.mode = Text("RAD", font=MONO, font_size=20, color=LCD_INK)
        self.mode.move_to(screen.get_corner(UL) + [0.3, -0.2, 0])
        self.value = self._digits("0")

        labels = [["sin", "cos", "tan"], ["7", "8", "9"], ["4", "5", "6"], ["1", "2", "3"], ["0", ".", "="]]
        keys = VGroup()
        self.cos_key = None
        for row in labels:
            r = VGroup()
            for lab in row:
                key = RoundedRectangle(corner_radius=0.1, width=0.8, height=0.58)
                is_cos = lab == "cos"
                key.set_fill(COS_COL if is_cos else "#4A4F54", 1).set_stroke(width=0)
                txt = Text(lab, font=FONT, font_size=24, color="#1A1A1A" if is_cos else "#F0F0F0").move_to(key)
                k = VGroup(key, txt)
                if is_cos:
                    self.cos_key = k
                r.add(k)
            keys.add(r.arrange(RIGHT, buff=0.15))
        keys.arrange(DOWN, buff=0.18).next_to(screen, DOWN, buff=0.35)
        self.add(body, screen, self.mode, self.value, keys)

    def _digits(self, s):
        t = Text(s, font=MONO, font_size=36, color=LCD_INK)
        t.move_to(self.screen.get_center() + [0, -0.15, 0]).align_to(self.screen, RIGHT).shift(0.18 * LEFT)
        return t

    def show(self, v):
        """Instantly show value v (a float, 6 decimals) or a string."""
        s = v if isinstance(v, str) else f"{v:.6f}"
        self.value.become(self._digits(s))

    def set_mode(self, s):
        new = Text(s, font=MONO, font_size=20, color=LCD_INK).move_to(self.mode)
        return Transform(self.mode, new)


class CosCalculator(BirdCameraSlide):
    def construct(self):
        calc = Calculator().move_to([-4.9, 0.1, 0])
        axes = Axes(
            x_range=[0, 1.2, 0.2],
            y_range=[0, 1.2, 0.2],
            x_length=4.9,
            y_length=4.9,
            tips=False,
            axis_config={"color": MUTED, "include_numbers": True, "font_size": 24},
        ).move_to([1.4, 0.75, 0])
        cos_graph = axes.plot(math.cos, x_range=[0, 1.2], color=COS_COL, stroke_width=5)
        diag = DashedLine(axes.c2p(0, 0), axes.c2p(1.2, 1.2), color=MUTED, stroke_width=3)
        cos_lab = T("y = cos x", size=30, color=COS_COL).next_to(axes.c2p(1.2, math.cos(1.2)), RIGHT, buff=0.15)
        diag_lab = T("y = x", size=30, color=MUTED).next_to(axes.c2p(1.2, 1.2), RIGHT, buff=0.15)
        presses = ValueTracker(0)
        count = counter("presses", presses, size=36)
        count.next_to(calc, DOWN, buff=0.2)
        cobweb = VGroup()
        dot = Dot(axes.c2p(0, 0), radius=0.07, color=BOX_COL)

        # 1. Type 0
        self.beat("- type 0, press cos, again and again")
        self.play(FadeIn(calc, shift=0.3 * RIGHT), run_time=0.8)
        self.play(Create(axes), run_time=1.0)
        self.play(Create(diag), FadeIn(diag_lab), run_time=0.6)
        self.play(Create(cos_graph), FadeIn(cos_lab), run_time=0.8)
        self.play(FadeIn(dot), FadeIn(count), run_time=0.4)
        say = caption("Type 0. Now press cos, again and again.", size=34).set_x(1.4)
        self.play(FadeIn(say), run_time=0.5)

        state = {"x": 0.0, "n": 0}

        def press(rt, f=math.cos, web_color=FG):
            x = state["x"]
            c = f(x)
            v = Line(axes.c2p(x, x), axes.c2p(x, c)).set_stroke(web_color, 2.5)
            h = Line(axes.c2p(x, c), axes.c2p(c, c)).set_stroke(web_color, 2.5)
            cobweb.add(v, h)
            state["x"] = c
            state["n"] += 1
            if rt >= 0.25:
                self.play(Indicate(calc.cos_key, color=BOX_COL, scale_factor=1.12), run_time=rt * 0.35)
                calc.show(c)
                presses.set_value(state["n"])
                self.play(Create(v), run_time=rt * 0.3)
                self.play(Create(h), dot.animate.move_to(axes.c2p(c, c)), run_time=rt * 0.35)
            else:
                calc.show(c)
                presses.set_value(state["n"])
                self.play(
                    Indicate(calc.cos_key, color=BOX_COL, scale_factor=1.12),
                    Create(VGroup(v, h)),
                    dot.animate.move_to(axes.c2p(c, c)),
                    run_time=rt,
                )

        # 2. One press
        self.beat("- 0 -> 1")
        self.play(FadeOut(say), run_time=0.3)
        press(1.5)

        # 3. Four more, slowly
        self.beat("- watch it spiral in")
        for _ in range(SLOW_PRESSES):
            press(1.0)

        # 4. Keep pressing: it settles at 0.739085
        self.beat("- keep pressing\n- 0.74 at press 11, stuck from 36")
        for rt in FAST_TIMES:
            press(rt)
        a = state["x"]
        if ZOOM:
            self.camera.frame.save_state()
            self.play(self.camera.frame.animate.scale(ZOOM).move_to(axes.c2p(a, a)), run_time=1.5)
            self.wait(1.0)
            self.play(Restore(self.camera.frame), run_time=1.2)

        # 5. A fixed point: cos is fond of 0.739085
        self.beat("- fixed point\n- Smullyan: cos is fond of it")
        lab = T("0.739085", size=30, color=BOX_COL).move_to(axes.c2p(0.95, 0.18))
        pointer = Arrow(lab.get_top(), dot.get_center(), buff=0.12, color=BOX_COL, stroke_width=3)
        eq = F("cos(0.739085) = 0.739085", {"cos": COS_COL}, size=40)
        fp = T("A fixed point: pressing cos changes nothing.", size=32)
        VGroup(eq, fp).arrange(DOWN, buff=0.2).to_edge(DOWN, buff=0.35).set_x(1.4)
        self.play(FadeIn(lab), GrowArrow(pointer), Flash(dot, color=BOX_COL), run_time=0.8)
        self.play(Write(eq), FadeIn(fp), run_time=1.2)

        self.beat("- define: fond of")
        fond = VGroup(
            F("X is fond of A  when  X(A) = A", {"X": X_COL}, size=40),
            F("cos is fond of 0.739085", {"cos": COS_COL}, size=40),
        ).arrange(DOWN, buff=0.2).to_edge(DOWN, buff=0.35).set_x(1.4)
        bg = BackgroundRectangle(fond, color=BG, fill_opacity=1, buff=0.2)
        self.play(FadeOut(VGroup(eq, fp)), run_time=0.4)
        self.play(FadeIn(bg), Write(fond[0]), run_time=1.0)
        self.play(FadeIn(fond[1], shift=0.2 * UP), run_time=0.8)

        # 6. Degrees: a different function, a different fixed point
        self.beat("- degrees: different function\n- try both at home")
        self.play(FadeOut(VGroup(fond, bg, lab, pointer, cobweb)), run_time=0.6)
        deg = lambda x: math.cos(math.radians(x))  # noqa: E731
        deg_graph = axes.plot(deg, x_range=[0, 1.2], color=COS_COL, stroke_width=5)
        deg_lab = T("y = cos(x°)", size=30, color=COS_COL).next_to(axes.c2p(1.2, deg(1.2)), RIGHT, buff=0.15)
        deg_lab.shift(0.35 * DOWN)
        calc.show("0")
        state["x"], state["n"] = 0.0, 0
        presses.set_value(0)
        self.play(calc.set_mode("DEG"), run_time=0.5)
        self.play(
            Indicate(calc.mode, color=BOX_COL, scale_factor=1.4),
            Transform(cos_graph, deg_graph),
            Transform(cos_lab, deg_lab),
            dot.animate.move_to(axes.c2p(0, 0)),
            run_time=1.2,
        )
        for rt in [1.0, 1.0, 0.8, 0.8]:
            press(rt, f=deg)
        lab2 = T("0.999848", size=30, color=BOX_COL).next_to(dot, DL, buff=0.15)
        msg = VGroup(
            T("Degrees: a different function,", size=32),
            T("so a different fixed point. Try both at home!", size=32),
        ).arrange(DOWN, buff=0.15).to_edge(DOWN, buff=0.35).set_x(1.6)
        self.play(FadeIn(lab2), Flash(dot, color=BOX_COL), FadeIn(msg), run_time=1.0)
        self.end_scene()


class NoFixedPoint(BirdSlide):
    def construct(self):
        # 1. x + 1 and NOT have no fixed point
        self.beat("- x + 1: never meets\n- NOT: swaps")
        axes = Axes(
            x_range=[0, 3, 1], y_range=[0, 4, 1], x_length=4.0, y_length=4.6, tips=False,
            axis_config={"color": MUTED, "include_numbers": True, "font_size": 24},
        ).move_to([-3.6, 0.5, 0])
        diag = DashedLine(axes.c2p(0, 0), axes.c2p(3, 3), color=MUTED, stroke_width=3)
        plus = axes.plot(lambda x: x + 1, x_range=[0, 3], color=COS_COL, stroke_width=5)
        lab_d = T("y = x", size=28, color=MUTED).next_to(axes.c2p(3, 3), RIGHT, buff=0.1)
        lab_p = T("y = x + 1", size=28, color=COS_COL).next_to(axes.c2p(3, 4), RIGHT, buff=0.1)
        left_say = T("never meet", size=30).next_to(axes, DOWN, buff=0.4)
        self.play(Create(axes), run_time=0.8)
        self.play(Create(diag), FadeIn(lab_d), Create(plus), FadeIn(lab_p), run_time=1.2)
        self.play(FadeIn(left_say), run_time=0.5)

        nb = Bird("NOT", NOT_COL, height=2.2).move_to([3.2, 1.6, 0])
        rows = VGroup(
            F("NOT(true) = false", {"NOT": NOT_COL}, size=36),
            F("NOT(false) = true", {"NOT": NOT_COL}, size=36),
        ).arrange(DOWN, buff=0.25).next_to(nb, DOWN, buff=0.5)
        self.play(GrowFromCenter(nb), run_time=0.6)
        self.play(LaggedStart(*[Write(r) for r in rows], lag_ratio=0.5), nb.speak(times=2), run_time=1.4)
        say = caption("Neither is fond of anything: no fixed point.", size=34)
        self.play(FadeIn(say), run_time=0.5)

        # 2. Hands up
        self.beat("- Q: every bird? vote")
        self.play(FadeOut(VGroup(axes, diag, plus, lab_d, lab_p, left_say, nb, rows, say)), run_time=0.6)
        card = hands_up("In the forest, is every bird\nfond of some bird?", ["yes", "no"])
        self.play(FadeIn(card, scale=0.9), run_time=0.6)
        self.end_scene()


class SageBird(BirdSlide):
    def construct(self):
        guide = FieldGuide(GUIDE_KM)
        self.add(guide)

        # 1. Any bird X
        self.beat("- X: any bird at all")
        x = Bird("X", X_COL, height=2.4).move_to([0, 0.5, 0]).turn_around()
        say_ = caption("Take any bird X. Is X fond of some bird?", size=34)
        self.play(GrowFromCenter(x), FadeIn(say_), run_time=0.8)

        # 2. The Lark: told X, it answers with the name of "a Lark thinking of X"
        self.beat("- the Lark: its rule")
        rule = F("L(X)(y) = X(y(y))", {"L": L_COL, "X": X_COL}, size=52).to_edge(UP, buff=0.4)
        self.play(FadeOut(say_), FadeOut(guide), x.animate.shrink_to(1.8).move_to(X_SPOT), Write(rule), run_time=1.0)
        d = lark_thinking_of(self, x, notes=[
            "- you tell a Lark: X",
            "- answers: a Lark thinking of X",
            "- here it is",
        ])
        name = T("a Lark thinking of X", size=30, color=L_COL).next_to(d.bird, DOWN, buff=0.2)
        self.play(FadeIn(name), run_time=0.6)

        # 3. That bird, told y: it asks X about "y(y)", without asking y
        lark = d.bird
        y = Bird("y", ANY2_COL, height=1.5).move_to([0.2, -2.0, 0]).turn_around()
        x_says = Bird("?", X_COL)  # X's answer: some bird
        tell(self, None, lark, name_of(y), at=[0.0, 1.5, 0], note="- tell it y", also=[GrowFromCenter(y)])
        tell(self, lark, x, desc(y, y, 0.8), at=[0.3, 0.1, 0], note="- tells X: y(y),\n  what y answers when told y\n- never asks y")
        tell(self, x, lark, name_of(x_says, 0.9), at=[2.0, 1.7, 0], note="- X answers some bird")
        ans = reply(self, lark, name_of(x_says, 0.9), at=[-1.2, 0.0, 0], note="- passes it on to you")
        self.beat("- asks only the bird whose answer it passes on\n- the rest: describes it")
        say_ = caption("A bird asks only the bird whose answer it passes on.", size=32)
        self.play(FadeIn(say_), Indicate(y, color=MUTED, scale_factor=1.05), run_time=0.8)

        # 4. Tell it its own name
        last = d_hears_d(self, x, d=d, clear=VGroup(rule, y, ans, say_, name), notes=[
            "- tell it its own name",
            "- answers some bird: paint it gold",
            "- rule: tells X what it answers to its name\n- describes; never works it out\n  (working it out = M(M))",
            "- X answers some bird",
            "- passed on to you",
            "- but that answer is the gold bird",
            "- tell X the gold bird",
            "- X told gold says gold: fond of it",
        ])

        # 5. Every bird; the names
        self.beat("- every bird is fond of some bird\n- Smullyan: sage bird; CS: Y combinator")
        eq = fond_eq(x).move_to([0, 0.8, 0])
        every = T("Every bird is fond of some bird.", size=40, weight=BOLD).next_to(eq, DOWN, buff=0.6)
        names = T("Smullyan calls it a sage bird. Computer scientists: the Y combinator.", size=28, color=MUTED)
        names.to_edge(DOWN, buff=0.4)
        guide = FieldGuide(GUIDE_KM + [("L", L_COL, "L")])
        self.play(FadeOut(last), FadeOut(x), run_time=0.6)
        self.play(FadeIn(eq), FadeIn(every), run_time=1.0)
        self.play(FadeIn(names), FadeIn(guide, shift=0.2 * DOWN), run_time=0.8)
        self.play(flash_box(guide))
        self.end_scene()
