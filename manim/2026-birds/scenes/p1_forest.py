"""Part 1, the forest (2:00-5:00): Forest, Kestrel.

EDIT (how to change this part):
  - Bird sizes: the `height=` of each Bird(...). Positions: .move_to([x, y, 0])
    (the screen is about 14.2 wide and 8 tall, centre at 0, 0).
  - The waiting pulse (self.loop) repeats until you click; its speed is the
    run_time in that block.
  - Re-render only one scene: make one S=Kestrel, then make present.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from birds import *  # noqa: E402,F403


class Forest(BirdSlide):
    def construct(self):
        # 1. The forest
        self.beat("- Smullyan's forest (1985)\n- every bird talks")
        spots = [(-5.2, 1.6), (-1.8, 2.2), (1.8, 1.7), (5.0, 2.1), (-3.6, -1.3), (0.2, -1.0), (3.8, -1.4)]
        kinds = [("K", K_COL), ("x", ANY_COL), ("M", M_COL), ("y", ANY2_COL), ("", ANY2_COL), ("M", M_COL), ("", ANY_COL)]
        flock = VGroup(
            *[Bird(l, c, height=1.5).move_to([x, y, 0]) for (l, c), (x, y) in zip(kinds, spots)]
        )
        credit = caption("Birds from Raymond Smullyan, To Mock a Mockingbird (1985)", size=30, color=MUTED)
        self.play(LaggedStart(*[GrowFromCenter(b) for b in flock], lag_ratio=0.12), run_time=1.6)
        self.play(FadeIn(credit), LaggedStart(*[b.blink() for b in flock[::2]], lag_ratio=0.2))
        self.play(LaggedStart(*[b.speak() for b in flock[1::2]], lag_ratio=0.2))

        # 2. The one rule
        self.beat("- call a name, get a name back\n- we write x(y)")
        self.play(FadeOut(flock), FadeOut(credit), run_time=0.6)
        x = Bird("x", ANY_COL, height=2.4).move_to([-3.6, 0.3, 0])
        slot = slots_under(x, 1)
        rule1 = T("Call bird y’s name to bird x:", size=36)
        rule2 = T("x answers with the name of a bird.", size=36)
        rules = VGroup(rule1, rule2).arrange(DOWN, buff=0.2).to_edge(UP, buff=0.5)
        self.play(GrowFromCenter(x), FadeIn(slot), Write(rule1), run_time=1.0)
        y = Bird("y", ANY2_COL, height=1.2).move_to([-6.2, 3.0, 0])
        self.play(FadeIn(y, shift=0.3 * RIGHT), run_time=0.5)
        self.play(Transform(y, into_slot(y, slot[0])), run_time=0.9)
        answer = Bird("?", X_COL, height=1.0)
        answer.move_to(x.get_right() + [2.4, 0.5, 0])
        b = bubble(answer, x.beak_top.get_right() + [0.1, 0, 0])
        self.play(x.speak(times=2), FadeIn(b, scale=0.8), Write(rule2), run_time=1.0)
        form = F("x(y)", size=64).move_to([3.4, -0.9, 0])
        what = T("“what x answers\nwhen it hears y”", size=30, color=MUTED).next_to(form, DOWN, buff=0.25)
        self.play(Write(form), FadeIn(what), run_time=1.0)
        self.end_scene()


class Kestrel(BirdSlide):
    def construct(self):
        # 1. K has two slots; x goes in the first
        self.beat("- Kestrel: two slots\n- fill one: it waits")
        k = Bird("K", K_COL, height=2.6).move_to([-3.0, 1.1, 0])
        name = T("Kestrel", size=40, color=K_COL).next_to(k, UP, buff=0.25)
        slots = slots_under(k, 2)
        self.play(GrowFromCenter(k), FadeIn(name), FadeIn(slots), run_time=1.0)
        x = Bird("x", ANY_COL, height=1.2).move_to([-6.3, 3.2, 0])
        self.play(FadeIn(x, shift=0.3 * RIGHT), run_time=0.5)
        self.play(Transform(x, into_slot(x, slots[0])), run_time=0.9)

        self.loop()
        self.play(
            Transform(slots[1], slots[1].lit(), rate_func=there_and_back),
            k.animate(rate_func=there_and_back).scale(1.04),
            run_time=1.4,
        )

        # 2. Hands up
        self.beat("- Q: what has K said so far?")
        card = hands_up("What has K answered so far?").scale(0.85).move_to([3.6, 0.6, 0])
        self.play(FadeIn(card, shift=0.3 * LEFT), run_time=0.6)

        self.beat("- a bird! still waiting")
        self.play(FadeOut(card), run_time=0.4)
        frame = boxed(VGroup(k, slots), buff=0.2)
        kx = F("K(x)", {"K": K_COL}, size=56).move_to([3.6, 1.4, 0])
        say = T("is itself a bird,\nwaiting for one more name.", size=34).next_to(kx, DOWN, buff=0.35)
        self.play(Create(frame), Write(kx), run_time=0.8)
        self.play(FadeIn(say), run_time=0.6)

        # 3. y goes in the second slot: y is forgotten, x pops out
        self.beat("- y in: forgets y\n- only remembers the first")
        self.play(FadeOut(frame), FadeOut(kx), FadeOut(say), run_time=0.5)
        y = Bird("y", ANY2_COL, height=1.2).move_to([-6.3, 3.2, 0])
        self.play(FadeIn(y, shift=0.3 * RIGHT), run_time=0.5)
        self.play(Transform(y, into_slot(y, slots[1])), run_time=0.9)
        self.play(k.speak(times=1), FadeOut(y, shift=0.6 * DOWN), run_time=0.8)
        out = Bird("x", ANY_COL, height=2.2).move_to([3.6, 1.0, 0])
        self.play(k.speak(times=1), Transform(x, out), run_time=1.0)
        rule = F("K(x)(y) = x", {"K": K_COL}, size=56).to_edge(DOWN, buff=1.2)
        joke = caption("The Kestrel only remembers the first thing it hears.", size=32, color=MUTED)
        self.play(Write(rule), run_time=1.0)
        self.play(FadeIn(joke), run_time=0.6)

        # 4. Into the field guide
        self.beat("- field guide: K")
        guide = FieldGuide([("K", K_COL, "K")])
        self.play(FadeIn(guide, shift=0.2 * DOWN), run_time=0.6)
        self.play(flash_box(guide))
        self.end_scene()
