"""Part 0, the hook (0:00-2:00): Title, Hook.

EDIT (how to change this part):
  - Your name and affiliation: SPEAKER and AFFILIATION below.
  - Wording: every on-screen sentence is a T(...) or caption(...) string.
  - Timing: `run_time=` on each self.play; the presentation also waits for
    your click at every self.beat(...), so pauses for talking cost nothing.
  - Re-render only this file: make one S=Title   (or S=Hook), then make present.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from birds import *  # noqa: E402,F403

SPEAKER = "David Castro-Perez"  # EDIT
AFFILIATION = "Royal Holloway, University of London"  # EDIT


class Title(BirdSlide):
    def construct(self):
        self.beat("- Hello\n- birds now, maths at the end")
        line1 = T("How Talking Birds", size=72, weight=BOLD)
        line2 = T("Broke Mathematics", size=72, weight=BOLD)
        title = VGroup(line1, line2).arrange(DOWN, buff=0.25).shift(0.4 * UP)
        who = VGroup(T(SPEAKER, size=34), T(AFFILIATION, size=28, color=MUTED))
        who.arrange(DOWN, buff=0.15).next_to(title, DOWN, buff=0.8)

        bird = Bird("M", M_COL, height=1.5)
        perch = line1.get_corner(UR) + [-0.9, 0, 0]
        bird.move_to(perch + [0, bird.height / 2 - 0.05, 0])
        flying = bird.copy().move_to([-8, 3.8, 0])

        self.play(Write(title), run_time=1.5)
        self.play(FadeIn(who, shift=0.2 * UP), run_time=0.8)
        self.add(flying)
        self.play(
            MoveAlongPath(flying, ArcBetweenPoints(flying.get_center(), bird.get_center(), angle=-0.8)),
            run_time=1.6,
            rate_func=smooth,
        )
        self.remove(flying)
        self.add(bird)
        self.play(bird.speak(times=2))
        self.play(bird.blink())
        self.end_scene()


class Hook(BirdSlide):
    def construct(self):
        # 1. The frozen program
        self.beat("- Q: warn before a freeze?")
        win = RoundedRectangle(corner_radius=0.2, width=7.0, height=4.2)
        win.set_fill(PANEL, 1).set_stroke(FAINT, 2)
        bar = Rectangle(width=7.0, height=0.6).set_fill(FAINT, 1).set_stroke(width=0)
        bar.align_to(win, UP)
        bar_text = T("My Program (Not Responding)", size=26).move_to(bar)
        spinner = VGroup()
        for i in range(12):
            d = rotate_vector(RIGHT, i * TAU / 12)
            spinner.add(Line(0.35 * d, 0.8 * d).set_stroke(FG, 8, opacity=0.15 + 0.85 * i / 11))
        spinner.move_to(win.get_center() + 0.3 * DOWN)
        window = VGroup(win, bar, bar_text, spinner).shift(0.6 * UP)
        q = caption("Could your computer warn you before a program freezes?", size=38)
        self.play(FadeIn(window, scale=0.9), run_time=0.8)
        self.play(Write(q), run_time=1.2)
        self.loop()
        self.play(Rotate(spinner, angle=-TAU, about_point=spinner.get_center()), run_time=1.5, rate_func=linear)

        # 2. Hilbert's dream
        self.beat("- Hilbert, 1930\n- dream: a method for every question")
        self.play(FadeOut(window), FadeOut(q), run_time=0.6)
        where = T("Königsberg, 8 September 1930", size=32, color=MUTED).to_edge(UP, buff=1.0)
        de = T("Wir müssen wissen. Wir werden wissen.", size=50, slant=ITALIC)
        en = T("We must know. We will know.", size=50, weight=BOLD)
        who = T("David Hilbert", size=32, color=MUTED)
        quote = VGroup(de, en, who).arrange(DOWN, buff=0.4).next_to(where, DOWN, buff=0.7)
        self.play(FadeIn(where), run_time=0.6)
        self.play(Write(de), run_time=1.5)
        self.play(FadeIn(en, shift=0.2 * UP), FadeIn(who), run_time=0.8)

        self.beat("- mechanical method = a program")
        dream = T("His dream: a mechanical method\nthat answers every maths question.", size=36)
        dream.next_to(quote, DOWN, buff=0.7)
        self.play(Write(dream), run_time=1.5)

        # 3. The promise
        self.beat("- spoiler: it broke")
        self.play(FadeOut(VGroup(where, quote, dream)), run_time=0.6)
        broke = T("The dream broke.", size=64, weight=BOLD).shift(1.2 * UP)
        how = T("Here’s how, told with birds.", size=40).next_to(broke, DOWN, buff=0.4)
        flock = VGroup(
            Bird("K", K_COL, height=1.3),
            Bird("M", M_COL, height=1.3),
            Bird("x", ANY_COL, height=1.3),
            Bird("y", ANY2_COL, height=1.3),
        ).arrange(RIGHT, buff=0.8).to_edge(DOWN, buff=0.8)
        self.play(Write(broke), run_time=1.0)
        self.play(FadeIn(how), LaggedStart(*[GrowFromCenter(b) for b in flock], lag_ratio=0.2), run_time=1.2)
        self.play(LaggedStart(*[b.hop() for b in flock], lag_ratio=0.15))
        self.end_scene()
