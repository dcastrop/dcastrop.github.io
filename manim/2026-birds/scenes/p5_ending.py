"""Part 5, so what (25:00-27:00): Ending.

EDIT (how to change this part):
  - SLIDES_URL is what the QR code opens: the web version of this talk.
  - The last slide loops (the birds blink) until you stop presenting.
  - Re-render: make one S=Ending, then make present.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from birds import *  # noqa: E402,F403

SLIDES_URL = "https://dcastrop.github.io/manim/2026-birds/web/"  # EDIT


class Ending(BirdSlide):
    def construct(self):
        # 1. No perfect checker
        self.beat("- no checker right about every program\n- real tools: yes / no / don't know")
        head = T("No checker can be right about every program.", size=40, weight=BOLD).to_edge(UP, buff=0.9)
        chips = VGroup(
            VGroup(tick(0.5), T("yes", size=34)).arrange(RIGHT, buff=0.2),
            VGroup(cross(0.45), T("no", size=34)).arrange(RIGHT, buff=0.2),
            VGroup(T("?", size=48, color=BOX_COL, weight=BOLD), T("don’t know", size=34)).arrange(RIGHT, buff=0.2),
        ).arrange(RIGHT, buff=1.2).move_to([0, 0.4, 0])
        real = T("So real tools answer: yes, no, or don’t know.", size=34).next_to(chips, UP, buff=0.7)
        cohen = T("No perfect bug finder. No perfect virus scanner (Fred Cohen, 1980s).", size=30, color=MUTED)
        cohen.next_to(chips, DOWN, buff=0.9)
        self.play(Write(head), run_time=1.2)
        self.play(FadeIn(real), run_time=0.6)
        self.play(LaggedStart(*[FadeIn(c, shift=0.2 * UP) for c in chips], lag_ratio=0.3), run_time=1.0)
        self.play(FadeIn(cohen), run_time=0.6)

        # 2. Or ban birds that talk about themselves
        self.beat("- or ban self-talk: no M, no Lark...\n- Lean, Rocq: I use it in my research")
        self.play(FadeOut(VGroup(head, real, chips, cohen)), run_time=0.6)

        def banned(bird):
            ring = Circle(radius=0.62 * bird.height, color=NOT_COL, stroke_width=10).move_to(bird)
            slash = Line(ring.point_at_angle(3 * PI / 4), ring.point_at_angle(-PI / 4), color=NOT_COL, stroke_width=10)
            return VGroup(ring, slash)

        title = T("Or ban birds that talk about themselves.", size=44, weight=BOLD).to_edge(UP, buff=0.7)
        m = Bird("M", M_COL, height=1.6).move_to([-5.3, 0.2, 0])
        lark = Bird("L", L_COL, height=1.6).move_to([-3.1, 0.2, 0])
        more = T("…", size=60, color=MUTED).move_to([-1.6, 0.0, 0])
        bans = VGroup(banned(m), banned(lark))
        words = VGroup(
            T("Lean and Rocq reject x(x),", size=36),
            T("so every program finishes,", size=36),
            T("and computers can check proofs.", size=36),
            T("I use it extensively in my research.", size=32, color=MUTED),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.3).move_to([3.3, 0.0, 0])
        self.play(FadeIn(title), GrowFromCenter(m), GrowFromCenter(lark), FadeIn(more), run_time=0.8)
        self.play(*[Create(b) for b in bans], run_time=0.8)
        self.play(LaggedStart(*[FadeIn(w, shift=0.1 * DOWN) for w in words], lag_ratio=0.35), run_time=2.0)

        # 3. Takeaway
        self.beat("- takeaway")
        self.play(FadeOut(VGroup(title, m, lark, more, bans, words)), run_time=0.6)
        take = VGroup(
            T("Let birds talk about themselves,", size=50, weight=BOLD),
            T("and you get questions no bird can answer.", size=50, weight=BOLD),
        ).arrange(DOWN, buff=0.35)
        self.play(Write(take[0]), run_time=1.2)
        self.play(Write(take[1]), run_time=1.4)

        # 4. Read Smullyan; the slides; thank you
        self.beat("- read Smullyan\n- slides: QR")
        self.play(FadeOut(take), run_time=0.6)
        thanks = T("Thank you!", size=64, weight=BOLD).to_edge(UP, buff=0.8)
        read = VGroup(
            T("Read:", size=32, color=MUTED),
            T("Raymond Smullyan,", size=36),
            T("To Mock a Mockingbird (1985)", size=36, slant=ITALIC),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.15).move_to([-3.0, 0.3, 0])
        qr = qr_code(SLIDES_URL, size=2.8).move_to([3.4, 0.2, 0])
        url = T(SLIDES_URL.replace("https://", ""), size=24, color=MUTED).next_to(qr, DOWN, buff=0.25)
        flock = VGroup(
            Bird("K", K_COL, height=1.1),
            Bird("M", M_COL, height=1.1),
            Bird("H", H_COL, height=1.1),
            Bird("G", G_COL, height=1.1),
        ).arrange(RIGHT, buff=0.6).to_edge(DOWN, buff=0.35).shift(3.0 * LEFT)
        self.play(Write(thanks), run_time=0.8)
        self.play(FadeIn(read), FadeIn(qr), FadeIn(url), run_time=0.8)
        self.play(LaggedStart(*[GrowFromCenter(b) for b in flock], lag_ratio=0.2), run_time=1.0)

        self.loop()
        self.play(LaggedStart(*[b.blink() for b in flock], lag_ratio=0.25), run_time=1.2)
        self.wait(1.5)
