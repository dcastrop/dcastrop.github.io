"""Part 1, the forest (2:00-5:00): Forest, Kestrel.

EDIT (how to change this part):
  - Bird sizes: the `height=` of each Bird(...). Positions: .move_to([x, y, 0])
    (the screen is about 14.2 wide and 8 tall, centre at 0, 0).
  - Speech bubbles: `tell(self, speaker, listener, name, at=...)`, where `at`
    is the bubble's centre; speaker None is you. `speed=` makes it faster.
    `note="..."` puts a click before that bubble (the one before stays on
    screen while you talk); delete the note to drop the click.
  - Speed: SLOW in birds/base.py stretches every animation; PACE in
    birds/talking.py only the conversations.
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
        self.beat("- call a name, get a name back\n- only the name travels")
        self.play(FadeOut(flock), FadeOut(credit), run_time=0.6)
        x = Bird("x", ANY_COL, height=2.4).move_to([-3.6, -0.6, 0])
        y = Bird("y", ANY2_COL, height=1.6).move_to([5.0, 1.0, 0])
        rule1 = T("Call bird y’s name to bird x:", size=36)
        rule2 = T("x answers with the name of a bird.", size=36)
        rules = VGroup(rule1, rule2).arrange(DOWN, buff=0.2).to_edge(UP, buff=0.5)
        self.play(GrowFromCenter(x), GrowFromCenter(y), Write(rule1), run_time=1.0)
        tell(self, None, x, name_of(y), at=[-1.0, 1.0, 0])
        reply(self, x, name_of(Bird("?", X_COL), 1.0), at=x.head.get_center() + [2.6, 0.6, 0],
              note="- x answers: some bird's name\n- we write x(y)", also=[Write(rule2)])
        form = F("x(y)", size=64).move_to([3.4, -1.3, 0])
        what = T("“what x answers\nwhen it hears y”", size=30, color=MUTED).next_to(form, DOWN, buff=0.25)
        self.play(Write(form), FadeIn(what), run_time=1.0)
        self.end_scene()


class Kestrel(BirdSlide):
    def construct(self):
        # 1. The rule first
        self.beat("- Kestrel: K(x)(y) = x\n- call x, then y: you get x")
        k = Bird("K", K_COL, height=2.4).move_to([-4.4, -1.0, 0])
        name = T("Kestrel", size=40, color=K_COL).next_to(k, DOWN, buff=0.25)
        rule = F("K(x)(y) = x", {"K": K_COL}, size=56).to_edge(UP, buff=0.6)
        self.play(GrowFromCenter(k), FadeIn(name), Write(rule), run_time=1.2)
        x, y = Bird("x", ANY_COL), Bird("y", ANY2_COL)

        # 2. A question the rule lets them answer
        self.beat("- Q: only x? vote")
        card = hands_up("You call x to K.\nWhat does K answer?", ["x", "nothing yet", "the name of some bird"])
        card.scale(0.8).move_to([2.6, -0.6, 0])
        self.play(FadeIn(card, shift=0.3 * LEFT), run_time=0.8)

        # 3. The answer: the name of a bird, "K thinking of x"
        self.beat("- you tell K: x")
        self.play(FadeOut(card), run_time=0.5)
        tell(self, None, k, name_of(x), at=[-1.6, 1.4, 0])
        kx = heard(Bird("K", K_COL, height=2.4).move_to([2.4, -1.0, 0]), x, side=UL)
        what = caption("K answers with the name of a bird: K thinking of x.", size=32)
        said = reply(self, k, name_of(kx, 1.4), at=[-1.4, 1.2, 0],
                     note="- K answers: K thinking of x", also=[FadeIn(what)])

        # 4. Here is that bird. Call y to it: it says x
        self.beat("- here is that bird: K(x)")
        tag = F("K(x)", {"K": K_COL}, size=44).next_to(kx.bird, DOWN, buff=0.25)
        comes_in(self, said, kx)
        self.play(FadeIn(tag), FadeOut(what), run_time=0.6)
        tell(self, None, kx.bird, name_of(y), at=[-1.2, 1.4, 0], note="- call y to it")
        click(self, "- it says x")
        ans = say(kx.bird, name_of(x, 1.0), at=[5.0, -0.2, 0])
        ans[1].set_z_index(1)  # FadeIn adds the bubble last: keep the name above it
        self.play(FadeIn(ans[0]), TransformFromCopy(kx.cards[0], ans[1]), kx.bird.speak(times=2), run_time=1.2)
        joke = caption("The Kestrel only remembers the first thing it hears.", size=32, color=MUTED)
        self.play(FadeIn(joke), run_time=0.6)

        # 5. Into the field guide
        self.beat("- field guide: K")
        guide = FieldGuide([("K", K_COL, "K")])
        self.play(FadeOut(VGroup(rule, ans, joke)), run_time=0.5)
        self.play(FadeIn(guide, shift=0.2 * DOWN), run_time=0.6)
        self.play(flash_box(guide))
        self.end_scene()
