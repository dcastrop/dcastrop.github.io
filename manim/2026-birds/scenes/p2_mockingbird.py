"""Part 2, the Mockingbird (5:00-10:00): Mockingbird, MockingLoop, PythonCrash.

EDIT (how to change this part):
  - MockingLoop: STEP_TIMES lists how long each M(M) -> M(M) step takes;
    the list is the speed-up. COUNT_TO is where the step counter ends.
  - PythonCrash: the code is a plain string; the error lines follow it.
  - Re-render one scene: make one S=MockingLoop, then make present.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from birds import *  # noqa: E402,F403

GUIDE_K = [("K", K_COL, "K")]
GUIDE_KM = GUIDE_K + [("M", M_COL, "M")]

STEP_TIMES = [1.4, 1.0] + [0.7, 0.5, 0.4, 0.3, 0.22, 0.16, 0.12, 0.09, 0.07] + [0.05] * 12  # EDIT
COUNT_TO = 1_000_000  # EDIT


class Mockingbird(BirdSlide):
    def construct(self):
        guide = FieldGuide(GUIDE_K)
        self.add(guide)

        # 1. M has one slot; whatever it hears, it calls to itself
        self.beat("- Mockingbird: copycat\n- M(x) = x(x)")
        m = Bird("M", M_COL, height=2.6).move_to([-3.6, 0.9, 0])
        name = T("Mockingbird", size=40, color=M_COL).next_to(m, UP, buff=0.25)
        slot = slots_under(m, 1)
        self.play(GrowFromCenter(m), FadeIn(name), FadeIn(slot), run_time=1.0)
        x = Bird("x", ANY_COL, height=1.2).move_to([-6.6, 3.2, 0])
        self.play(FadeIn(x, shift=0.3 * RIGHT), run_time=0.5)
        self.play(Transform(x, into_slot(x, slot[0])), run_time=0.9)

        big_x = Bird("x", ANY_COL, height=2.2).move_to([2.6, 0.6, 0])
        x_slot = slots_under(big_x, 1)
        small_x = into_slot(x, x_slot[0])
        self.play(m.speak(times=2), run_time=0.8)
        self.play(
            FadeIn(x_slot),
            TransformFromCopy(x, big_x),
            TransformFromCopy(x, small_x),
            run_time=1.2,
        )
        rule = F("M(x) = x(x)", {"M": M_COL}, size=56).to_edge(DOWN, buff=1.2)
        say = caption("M calls x’s name to x itself.", size=32, color=MUTED)
        self.play(Write(rule), FadeIn(say), run_time=1.0)

        # 2. M(K): a Kestrel that has heard K
        self.beat("- M(K) = K(K)\n- a Kestrel, waiting")
        self.play(FadeOut(VGroup(big_x, x_slot, small_x, say)), FadeOut(x), run_time=0.6)
        k = Bird("K", K_COL, height=1.2).move_to([-6.6, 3.2, 0])
        self.play(FadeIn(k, shift=0.3 * RIGHT), run_time=0.5)
        self.play(Transform(k, into_slot(k, slot[0])), run_time=0.9)
        big_k = Bird("K", K_COL, height=2.2).move_to([2.6, 0.6, 0])
        k_slots = slots_under(big_k, 2)
        small_k = into_slot(k, k_slots[0])
        self.play(m.speak(times=2), run_time=0.8)
        self.play(
            FadeIn(k_slots),
            TransformFromCopy(k, big_k),
            TransformFromCopy(k, small_k),
            run_time=1.2,
        )
        mk = F("M(K) = K(K)", {"M": M_COL, "K": K_COL}, size=56).move_to(rule)
        say = caption("A Kestrel that has heard K, waiting for one more name.", size=32, color=MUTED)
        self.play(ReplacementTransform(rule, mk), FadeIn(say), run_time=1.0)
        self.play(Transform(k_slots[1], k_slots[1].lit(), rate_func=there_and_back), run_time=1.2)

        # 3. Hands up: M(M)?
        self.beat("- Q: M(M)? vote")
        self.play(FadeOut(VGroup(m, name, slot, k, big_k, k_slots, small_k, mk, say)), run_time=0.6)
        card = hands_up("What happens with M(M)?", ["it stops", "it explodes", "it never stops"])
        self.play(FadeIn(card, scale=0.9), run_time=0.6)
        self.end_scene()


class MockingLoop(BirdSlide):
    def construct(self):
        guide = FieldGuide(GUIDE_K)
        self.add(guide)

        self.beat("- M hears M")
        outer = Bird("M", M_COL, height=2.6).move_to([0, 1.0, 0])
        slot = slots_under(outer, 1)
        self.play(GrowFromCenter(outer), FadeIn(slot), run_time=0.8)
        inner = Bird("M", M_COL, height=1.2).move_to([-5.5, 3.2, 0])
        self.play(FadeIn(inner, shift=0.3 * RIGHT), run_time=0.5)
        self.play(Transform(inner, into_slot(inner, slot[0])), run_time=0.9)
        mm = F("M(M)", {"M": M_COL}, size=56).to_edge(DOWN, buff=1.1)
        self.play(Write(mm), run_time=0.6)

        steps = ValueTracker(0)
        count = counter("steps", steps)
        count.to_corner(UL, buff=0.5)
        self.play(FadeIn(count), run_time=0.4)

        home = outer.copy()  # where the outer bird always sits

        def step(rt, n):
            """M(M) -> M(M): the bird in the slot becomes the outer bird, and a
            copy of it goes into the slot. The picture ends exactly as it began."""
            nonlocal outer, inner
            new_outer = inner
            new_inner = into_slot(inner, slot[0])
            self.play(
                FadeOut(outer, scale=1.15),
                Transform(new_outer, home.copy()),
                FadeIn(new_inner, scale=0.5),
                run_time=rt,
            )
            outer, inner = new_outer, new_inner
            steps.set_value(n)

        # 1. The first step, slowly, with the rule
        self.beat("- rule: x = M\n- same picture again")
        why = F("M(x) = x(x),   so   M(M) = M(M)", {"M": M_COL}, size=44).move_to(mm)
        self.play(TransformMatchingShapes(mm, why), run_time=0.8)
        step(STEP_TIMES[0], 1)
        self.play(flash_box(VGroup(outer, slot)))

        # 2. ... and again, faster and faster
        self.beat("- faster: never changes")
        for i, rt in enumerate(STEP_TIMES[1:], start=2):
            step(rt, i)
        self.play(steps.animate.set_value(COUNT_TO), run_time=3.0, rate_func=rush_into)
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
