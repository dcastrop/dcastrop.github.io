"""Part 2, the Mockingbird (5:00-10:00): Mockingbird, MockingLoop, PythonCrash.

EDIT (how to change this part):
  - MockingLoop: STEP_TIMES lists how long each call (one Mockingbird calling
    "M" to the other) takes after the first; the list is the speed-up.
    COUNT_TO is where the counter ends.
  - PythonCrash: the code is a plain string; the error lines follow it.
  - Re-render one scene: make one S=MockingLoop, then make present.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from birds import *  # noqa: E402,F403

GUIDE_K = [("K", K_COL, "K")]
GUIDE_KM = GUIDE_K + [("M", M_COL, "M")]

STEP_TIMES = [3.3, 2.6, 2.0] + [1.4, 1.0, 0.7, 0.5, 0.35, 0.25, 0.18, 0.12, 0.09, 0.07] + [0.05] * 10  # EDIT
COUNT_TO = 1_000_000  # EDIT


class Mockingbird(BirdSlide):
    def construct(self):
        guide = FieldGuide(GUIDE_K)
        self.add(guide)

        # 1. M calls x's name to x, and passes x's answer on
        self.beat("- Mockingbird: copycat\n- M(x) = x(x)")
        m = Bird("M", M_COL, height=2.4).move_to([-4.2, -0.8, 0])
        name = T("Mockingbird", size=40, color=M_COL).next_to(m, DOWN, buff=0.25)
        x = Bird("x", ANY_COL, height=2.2).move_to([3.4, -0.8, 0]).turn_around()
        rule = F("M(x) = x(x)", {"M": M_COL}, size=56).to_edge(UP, buff=0.5)
        self.play(GrowFromCenter(m), FadeIn(name), GrowFromCenter(x), Write(rule), run_time=1.2)
        tell(self, None, m, name_of(x), at=[-1.4, 1.6, 0], note="- you tell M: x")
        tell(self, m, x, name_of(x), at=[-0.4, 1.1, 0], note="- M calls x's name to x")
        tell(self, x, m, name_of(Bird("?", X_COL), 0.9), at=[-0.4, 1.1, 0], note="- x answers some bird")
        say_ = caption("M calls x’s name to x, and passes x’s answer on to you.", size=32, color=MUTED)
        ans = reply(self, m, name_of(Bird("?", X_COL), 0.9), at=[-2.2, 1.6, 0],
                    note="- M passes it on to you", also=[FadeIn(say_)])

        # 2. M(K): K's answer is the name of "K thinking of K"
        self.beat("- now give M the Kestrel")
        self.play(FadeOut(VGroup(x, ans, say_)), run_time=0.6)
        k = Bird("K", K_COL, height=2.2).move_to([3.4, -0.8, 0]).turn_around()
        self.play(GrowFromCenter(k), run_time=0.6)
        tell(self, None, m, name_of(k), at=[-1.4, 1.6, 0], note="- you tell M: K")
        tell(self, m, k, name_of(k), at=[-0.4, 1.1, 0], note="- M calls K's name to K")
        kk = heard(k.copy(), k)  # the bird K names when it hears K
        tell(self, k, m, name_of(kk, 1.3), at=[-0.4, 1.2, 0], note="- K answers: K thinking of K")
        mk = F("M(K) = K(K)", {"M": M_COL, "K": K_COL}, size=56).move_to(rule)
        say_ = caption("M passes on K’s answer: the name of K thinking of K.", size=32, color=MUTED)
        ans = reply(self, m, name_of(kk, 1.3), at=[-2.2, 1.6, 0],
                    note="- M passes it on", also=[ReplacementTransform(rule, mk), FadeIn(say_)])

        # 3. Hands up: M(M)?
        self.beat("- Q: M(M)? vote")
        self.play(FadeOut(VGroup(m, name, k, ans, mk, say_)), run_time=0.6)
        card = hands_up("What happens with M(M)?", ["it stops", "it explodes", "it never stops"])
        self.play(FadeIn(card, scale=0.9), run_time=0.6)
        self.end_scene()


class MockingLoop(BirdSlide):
    def construct(self):
        guide = FieldGuide(GUIDE_K)
        self.add(guide)

        # You tell a Mockingbird "M"
        self.beat("- you tell M: M")
        a = Bird("M", M_COL, height=2.4).move_to([-3.6, -0.6, 0])
        b = Bird("M", M_COL, height=2.4).move_to([3.6, -0.6, 0]).turn_around()
        self.play(GrowFromCenter(a), run_time=0.6)
        tell(self, None, a, name_of(a), at=[0.0, 2.2, 0])
        mm = F("M(M)", {"M": M_COL}, size=56).to_edge(DOWN, buff=1.0)
        self.play(Write(mm), run_time=0.6)

        calls = ValueTracker(0)
        count = counter("calls", calls)
        count.to_corner(UL, buff=0.5)
        self.play(FadeIn(count), run_time=0.4)

        # 1. The first call, slowly, with the rule: it calls "M" to a Mockingbird
        self.beat("- calls M to a Mockingbird\n- where we started")
        why = F("M(x) = x(x),   so   M(M) = M(M)", {"M": M_COL}, size=44).move_to(mm)
        self.play(TransformMatchingShapes(mm, why), GrowFromCenter(b), run_time=0.8)
        tell(self, a, b, name_of(a), at=[0, 1.6, 0])
        calls.set_value(1)
        self.play(flash_box(b))

        # 2. ... and back, and back, faster and faster
        self.beat("- faster: nobody ever answers")
        speaker, listener = b, a
        for i, t in enumerate(STEP_TIMES[1:], start=2):
            tell(self, speaker, listener, name_of(speaker), at=[0, 1.6, 0], speed=TELL_TIME / t)
            speaker, listener = listener, speaker
            calls.set_value(i)
        self.play(calls.animate.set_value(COUNT_TO), run_time=3.0, rate_func=rush_into)
        never = caption("Same picture, forever: the smallest program that never finishes.", size=32)
        self.play(FadeOut(why), FadeIn(never), run_time=0.8)

        # 3. Into the field guide
        self.beat("- field guide: M")
        self.play(Transform(guide, guide.plus(("M", M_COL, "M"))), run_time=0.8)
        self.play(flash_box(guide))
        self.end_scene()


class PythonCrash(BirdSlide):
    def construct(self):
        self.beat("- same bird in Python\n- Python gives up")
        code = code_card("def M(x):\n    return x(x)\n\nM(M)", size=34).shift(1.3 * UP)
        self.play(FadeIn(code, shift=0.3 * UP), run_time=0.8)

        self.beat("- run it")
        err = VGroup(
            error_text("Traceback (most recent call last):", size=26),
            error_text("  ... (about a thousand times) ...", size=26),
            error_text("RecursionError: maximum recursion depth exceeded", size=28),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.15).next_to(code, DOWN, buff=0.6)
        self.play(LaggedStart(*[FadeIn(e, shift=0.1 * DOWN) for e in err], lag_ratio=0.5), run_time=1.6)
        say = caption("Python gives up. The birds never would.", size=34)
        self.play(FadeIn(say), run_time=0.6)
        self.end_scene()
