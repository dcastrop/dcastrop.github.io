"""Part 4, same recipe, three birds (16:00-25:00): LiarBird, HaltingBird, GodelBird.

Each scene gives the Lark a different bird X and replays Part 3's story
(`d_hears_d` in birds/talking.py), a little faster (REPLAY_SPEED).

EDIT (how to change this part):
  - REPLAY_SPEED: how much faster than Part 3 the story replays (1 = same);
    replay_notes: where each replay stops for a click (None = plays on).
  - LiarBird: LIAR_LINES is how many NOT(...) lines pile up; LIAR_TIMES how
    fast each appears.
  - HaltingBird: the two branches are plain text in `branch(...)`; the Python
    is in CONTRARY_PY.
  - GodelBird: the sentence numbers in NUMBERED are made up (say so); the
    dates are in the last beat.
  - Re-render one scene: make one S=HaltingBird, then make present.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from birds import *  # noqa: E402,F403

GUIDE_KML = [("K", K_COL, "K"), ("M", M_COL, "M"), ("L", L_COL, "L")]

REPLAY_SPEED = 1.2  # EDIT


def replay_notes(xn, it="gold"):
    """Four stops in each replay of the story; the other steps play on. A
    note is the speaker note for the slide it starts (see d_hears_d)."""
    return [
        f"- its own name; its answer: {it}\n- tells {xn}: {it}, described",
        None,
        None,
        f"- {xn} answers; passed on",
        None,
        f"- same bird: {it}\n- tell {xn}: {it}",
        None,
        f"- {xn} told {it} says {it}",
    ]
LIAR_LINES = 13  # EDIT
LIAR_TIMES = [0.9, 0.8, 0.7, 0.5, 0.4, 0.3, 0.25, 0.2, 0.15, 0.12, 0.1, 0.1]  # EDIT (one per line after the first)

CONTRARY_PY = """def contrary(p):
    if halts(p, p):       # H: does p(p) finish?
        while True: pass  # then loop forever
    # otherwise: stop

contrary(contrary)"""  # EDIT

NUMBERED = [  # EDIT: (sentence, made-up number)
    ("1 + 1 = 2", "#24 811"),
    ("There are infinitely many primes", "#7 309 556 120 …"),
]


def mini_mm(height=0.8):
    """The M(M) picture from Part 2, small: a Mockingbird calling "M" to a
    Mockingbird. Drawn full size, then shrunk, so the bubble keeps its shape."""
    a = Bird("M", M_COL, height=2.0)
    b = Bird("M", M_COL, height=2.0).turn_around().next_to(a, RIGHT, buff=0.5)
    talk = say(a, name_of(a, 0.8), at=VGroup(a, b).get_top() + [0, 0.8, 0])
    return VGroup(a, b, talk).scale(height / 2.0, scale_stroke=True)


class LiarBird(BirdSlide):
    def construct(self):
        guide = FieldGuide(GUIDE_KML)
        self.add(guide)

        # 1. X = NOT
        self.beat("- same recipe, X = NOT")
        nb = x_bird("NOT", NOT_COL)
        intro = caption("Same recipe, a new bird: X = NOT.", size=34)
        self.play(FadeOut(guide), GrowFromCenter(nb), FadeIn(intro), run_time=0.8)
        self.play(FadeOut(intro), run_time=0.3)
        story = d_hears_d(self, nb, speed=REPLAY_SPEED, notes=replay_notes("NOT"))

        self.beat("- NOT is fond of it\n- liar: this sentence is false")
        s_eq = fond_eq(nb).move_to([0, 0.6, 0])
        liar = caption("“This sentence is false.”", size=36)
        self.play(FadeOut(story), FadeOut(nb), run_time=0.6)
        self.play(Write(s_eq), FadeIn(liar), run_time=1.0)

        # 2. Run it: it never settles
        self.beat("- which bird? run it\n- never settles: M(M) again")
        self.play(FadeOut(VGroup(liar, s_eq)), run_time=0.8)
        lines = VGroup()
        size = 40
        for k in range(1, LIAR_LINES + 1):
            h = 0.5 * size / 40  # the gold bird, at the text's size
            first = VGroup(name_of(gold_bird(), h), T("=", size=size)) if k == 1 else VGroup(T("=", size=size))
            first.arrange(RIGHT, buff=0.12)
            body = VGroup(F("NOT(" * k, {"NOT": NOT_COL}, size=size), name_of(gold_bird(), h), T(")" * k, size=size))
            lines.add(VGroup(first, body.arrange(RIGHT, buff=0.06)).arrange(RIGHT, buff=0.15))
            size = max(14, size * 0.9)
        lines.arrange(DOWN, aligned_edge=LEFT, buff=0.12).to_corner(UL, buff=0.5)
        eq_x = lines[0][0][-1].get_left()[0]  # line up the "=" signs
        for line in lines[1:]:
            line.shift((eq_x - line[0][0].get_left()[0]) * RIGHT)
        self.play(FadeIn(lines[0], shift=0.2 * DOWN), run_time=0.8)
        for line, rt in zip(lines[1:], LIAR_TIMES):
            self.play(FadeIn(line, shift=0.15 * DOWN), run_time=rt)
        dots = T("… forever", size=30, color=MUTED).next_to(lines, DOWN, buff=0.2, aligned_edge=LEFT)
        self.play(FadeIn(dots), run_time=0.4)
        say = VGroup(
            T("In maths: a paradox.", size=30),
            T("In the forest: a program", size=30),
            T("that never finishes.", size=30),
        ).arrange(DOWN, buff=0.15, aligned_edge=LEFT).move_to([4.2, -1.5, 0])
        mm = mini_mm(0.9).move_to([4.0, 0.4, 0])
        again = T("M(M) again!", size=30, color=M_COL).next_to(mm, UP, buff=0.2)
        self.play(FadeIn(say), run_time=0.8)
        self.play(FadeIn(mm), FadeIn(again), run_time=0.6)
        self.end_scene()


class HaltingBird(BirdSlide):
    def construct(self):
        guide = FieldGuide(GUIDE_KML)
        self.add(guide)

        # 1. Suppose H exists
        self.beat("- imagine H exists\n- H reads p, never runs it")
        h = Bird("H", H_COL, height=2.3).move_to([-4.8, 0.6, 0])
        prog = VGroup(
            RoundedRectangle(corner_radius=0.12, width=1.6, height=1.9).set_fill(PANEL, 1).set_stroke(FAINT, 2),
        )
        for i, w in enumerate([1.1, 0.8, 1.0, 0.6, 0.9]):
            prog.add(Line(ORIGIN, w * RIGHT).set_stroke(MUTED, 5).move_to([-0.55 + w / 2, 0.6 - 0.3 * i, 0]))
        p_lab = T("p", size=40, weight=BOLD)
        prog.move_to([-1.6, 0.6, 0])
        p_lab.next_to(prog, UP, buff=0.15)
        glass = magnifier(1.3, color=H_COL).move_to(prog.get_center() + [-0.25, 0.1, 0])
        rules = VGroup(
            F("H(p) = YES   if p finishes", {"H": H_COL, "YES": BOX_COL}, size=36),
            F("H(p) = NO    if p runs forever", {"H": H_COL, "NO": BOX_COL}, size=36),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.3).move_to([3.4, 0.6, 0])
        say = caption("Suppose someone sells us H. H reads p: it never runs it.", size=32)
        self.play(GrowFromCenter(h), FadeOut(guide), run_time=0.6)
        self.play(FadeIn(prog), FadeIn(p_lab), run_time=0.5)
        self.play(FadeIn(glass, shift=0.3 * RIGHT), run_time=0.5)
        self.play(glass.animate.shift(0.5 * RIGHT + 0.3 * DOWN), run_time=0.6)
        self.play(glass.animate.shift(0.5 * LEFT + 0.3 * UP), run_time=0.6)
        self.play(LaggedStart(*[Write(r) for r in rules], lag_ratio=0.6), h.speak(times=2), run_time=1.6)
        self.play(FadeIn(say), run_time=0.5)

        # 2. The Contrary bird
        self.beat("- Contrary: opposite of H")
        self.play(FadeOut(VGroup(prog, p_lab, glass, rules, say, h)), run_time=0.8)
        c = Bird("C", CON_COL, height=2.3).move_to([-4.6, -0.1, 0])
        name = T("Contrary", size=40, color=CON_COL).next_to(c, UP, buff=0.2)
        steps = VGroup(
            F("C(p):   ask H about p", {"C": CON_COL, "H": H_COL}, size=36),
            F("if YES:   loop forever", {"YES": BOX_COL}, size=36),
            F("if NO:    stop", {"NO": BOX_COL}, size=36),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.35).move_to([0.4, -0.1, 0])
        steps[1:].shift(0.6 * RIGHT)
        loop_icon = mini_mm(0.9).next_to(steps[1], RIGHT, buff=0.35)
        stop_icon = tick(0.45).next_to(steps[2], RIGHT, buff=0.35)
        self.play(GrowFromCenter(c), FadeIn(name), run_time=0.6)
        self.play(Write(steps[0]), run_time=0.8)
        self.play(Write(steps[1]), FadeIn(loop_icon), run_time=0.8)
        self.play(Write(steps[2]), FadeIn(stop_icon), run_time=0.8)
        say = caption("The Contrary bird does the opposite of what H predicts.", size=32)
        self.play(FadeIn(say), c.speak(times=2), run_time=0.8)

        # 3. The same recipe, with X = C
        self.beat("- same recipe, X = C")
        self.play(FadeOut(VGroup(c, name, steps, loop_icon, stop_icon, say)), run_time=0.6)
        cb = x_bird("C", CON_COL)
        self.play(GrowFromCenter(cb), run_time=0.5)
        story = d_hears_d(self, cb, speed=REPLAY_SPEED, notes=replay_notes("C"))

        self.beat("- C is fond of it\n- it asks H about itself")
        s_eq = fond_eq(cb).move_to([0, 0.6, 0])
        say = caption("The gold bird asks H about itself, then does the opposite.", size=34)
        self.play(FadeOut(story), FadeOut(cb), run_time=0.6)
        self.play(Write(s_eq), FadeIn(say), run_time=1.0)

        # 4. Both answers are wrong
        def branch(says, means, then, x):
            col = VGroup(
                F(says, {"H": H_COL, "YES": BOX_COL, "NO": BOX_COL}, size=36),
                T(means, size=30, color=MUTED),
                Arrow(UP, DOWN, color=FG).scale(0.5),
                T(then, size=36),
                VGroup(cross(0.5), T("H was wrong", size=34)).arrange(RIGHT, buff=0.25),
            ).arrange(DOWN, buff=0.22)
            return col.move_to([x, -0.2, 0])

        self.beat("- if H says YES...")
        self.play(FadeOut(say), s_eq.animate.scale(0.7).to_edge(UP, buff=0.4), run_time=0.8)
        yes = branch("H says YES", "“it finishes”", "so it loops forever", -3.6)
        no = branch("H says NO", "“it runs forever”", "so it stops", 1.8)
        self.play(LaggedStart(*[FadeIn(m, shift=0.1 * DOWN) for m in yes], lag_ratio=0.5), run_time=2.0)

        self.beat("- if H says NO...")
        self.play(LaggedStart(*[FadeIn(m, shift=0.1 * DOWN) for m in no], lag_ratio=0.5), run_time=2.0)

        self.beat("- H can't exist\n- like sqrt 2 irrational")
        concl = VGroup(
            T("Every answer is wrong, so H can’t exist.", size=42, weight=BOLD),
            T("A proof by contradiction, like “√2 is irrational”.", size=30, color=MUTED),
        ).arrange(DOWN, buff=0.2).to_edge(DOWN, buff=0.4)
        self.play(Write(concl[0]), run_time=1.2)
        self.play(FadeIn(concl[1]), run_time=0.6)

        # 5. The same proof in Python; Turing
        self.beat("- AQA: unsolvable; this is why\n- Turing 1936, aged 23")
        self.play(FadeOut(VGroup(yes, no, concl, s_eq)), run_time=0.6)
        code = code_card(CONTRARY_PY, size=30).shift(1.2 * UP)
        self.play(FadeIn(code, shift=0.3 * UP), run_time=0.8)
        tail = VGroup(
            T("Your syllabus: the halting problem is unsolvable. This is why.", size=34),
            T("Alan Turing, 1936, aged 23: the face on the £50 note.", size=30, color=MUTED),
        ).arrange(DOWN, buff=0.25).next_to(code, DOWN, buff=0.6)
        self.play(FadeIn(tail[0]), run_time=0.6)
        self.play(FadeIn(tail[1]), run_time=0.6)
        self.end_scene()


class GodelBird(BirdSlide):
    def construct(self):
        guide = FieldGuide(GUIDE_KML)
        self.add(guide)

        # 1. Sentences have numbers
        self.beat("- sentences have numbers\n- so they talk about sentences")
        rows = VGroup()
        for sentence, number in NUMBERED:
            rows.add(
                VGroup(
                    T(sentence, size=36),
                    T("is called", size=28, color=MUTED),
                    T(number, size=36, color=G_COL),
                ).arrange(RIGHT, buff=0.35)
            )
        rows.arrange(DOWN, buff=0.6).move_to([0, 0.6, 0])
        note = T("(made-up numbers: Gödel’s real ones are huge)", size=26, color=MUTED).next_to(rows, DOWN, buff=0.5)
        say = VGroup(
            T("Every sentence gets a number, its name.", size=32),
            T("So sentences can talk about sentences.", size=32),
        ).arrange(DOWN, buff=0.15).to_edge(DOWN, buff=0.4)
        self.play(LaggedStart(*[FadeIn(r, shift=0.2 * RIGHT) for r in rows], lag_ratio=0.5), run_time=1.6)
        self.play(FadeIn(note), FadeIn(say), run_time=0.6)

        # 2. The bird U: "... can't be proved"
        self.beat("- U, told a sentence:\n  that sentence can't be proved")
        self.play(FadeOut(VGroup(rows, note, say, guide)), run_time=0.5)
        u = Bird("U", U_COL, height=2.0).move_to([-4.6, 0.6, 0])
        u_rule = VGroup(
            F("Told a sentence’s name, U answers:", {"U": U_COL}, size=38),
            T("“that sentence can’t be proved.”", size=38),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.25).next_to(u, RIGHT, buff=0.5)
        self.play(GrowFromCenter(u), Write(u_rule), run_time=1.0)

        self.beat("- same recipe, X = U")
        ub = x_bird("U", U_COL)
        self.play(FadeOut(u), FadeOut(u_rule), run_time=0.5)
        self.play(GrowFromCenter(ub), run_time=0.5)
        story = d_hears_d(self, ub, answer=Bird("G", G_COL), speed=REPLAY_SPEED, notes=replay_notes("U", "G"))

        self.beat("- U is fond of G\n- G: G can't be proved")
        g_eq = fond_eq(ub, answer=Bird("G", G_COL)).move_to([0, 0.6, 0])
        g_say = caption("Gödel called this bird G. G says: “G can’t be proved.”", size=34)
        self.play(FadeOut(story), FadeOut(ub), run_time=0.6)
        self.play(Write(g_eq), FadeIn(g_say), run_time=1.0)

        # 3. G is true and can't be proved
        self.beat("- if provable: maths proves something false")
        self.play(FadeOut(VGroup(g_eq, g_say)), run_time=0.6)
        g = Bird("G", G_COL, height=2.2).move_to([-4.9, 0.0, 0])
        b = bubble(T("“G can’t be proved.”", size=30).move_to([-4.3, 2.4, 0]), g.beak_top.get_top() + [0.05, 0.05, 0])
        lines = VGroup(
            T("If maths proved G, it would prove something false.", size=30),
            T("Maths never proves false things (we hope!).", size=30),
            T("So G can’t be proved…", size=30),
            T("…which is exactly what G says. So G is true.", size=30),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.4).move_to([2.0, 0.0, 0])
        self.play(GrowFromCenter(g), run_time=0.6)
        self.play(FadeIn(b), g.speak(times=2), run_time=0.8)
        self.play(FadeIn(lines[0], shift=0.1 * DOWN), run_time=0.8)
        self.play(FadeIn(lines[1], shift=0.1 * DOWN), run_time=0.8)

        self.beat("- so unprovable, so true")
        self.play(FadeIn(lines[2], shift=0.1 * DOWN), run_time=0.8)
        self.play(FadeIn(lines[3], shift=0.1 * DOWN), run_time=0.8)
        ok = tick(0.6, color=G_COL).next_to(g, DOWN, buff=0.3).shift(0.5 * LEFT)
        lock = padlock(0.6).next_to(ok, RIGHT, buff=1.0)
        labels = VGroup(T("true", size=26, color=MUTED).next_to(ok, DOWN, buff=0.12),
                        T("no proof", size=26, color=MUTED).next_to(lock, DOWN, buff=0.12))
        self.play(FadeIn(ok, scale=0.6), FadeIn(lock, scale=0.6), FadeIn(labels), run_time=0.8)

        # 4. True but unprovable; a new rule makes a new G
        self.beat("- true, not provable from these rules\n- new rule, new G")
        self.play(FadeOut(lines), run_time=0.5)
        msg = VGroup(
            T("True, but not provable from these rules.", size=36, weight=BOLD),
            T("Add G as a new rule, and a new G appears.", size=34),
        ).arrange(DOWN, buff=0.3).move_to([2.0, 0.8, 0])
        g2 = Bird("G′", G_COL, height=1.8).move_to([2.0, -1.8, 0])
        self.play(Write(msg[0]), run_time=1.0)
        self.play(FadeIn(msg[1]), run_time=0.6)
        self.play(GrowFromCenter(g2), run_time=0.6)
        self.play(g2.speak(times=2), run_time=0.6)

        # 5. Königsberg
        self.beat("- day before Hilbert's speech")
        self.play(FadeOut(VGroup(g, b, ok, lock, labels, msg, g2)), run_time=0.6)
        where = T("Königsberg, September 1930", size=34, color=MUTED).to_edge(UP, buff=1.1)
        line = Line(5 * LEFT, 5 * RIGHT, color=FAINT, stroke_width=4).shift(0.6 * UP)
        d7 = Dot(line.point_from_proportion(0.25), radius=0.1, color=G_COL)
        d8 = Dot(line.point_from_proportion(0.75), radius=0.1, color=FG)
        e7 = VGroup(
            T("7 September", size=34, weight=BOLD),
            T("Gödel, aged 24, mentions", size=30),
            T("this at a round table.", size=30),
        ).arrange(DOWN, buff=0.12).next_to(d7, DOWN, buff=0.4)
        e8 = VGroup(
            T("8 September", size=34, weight=BOLD),
            T("Hilbert: “We must know.", size=30),
            T("We will know.”", size=30),
        ).arrange(DOWN, buff=0.12).next_to(d8, DOWN, buff=0.4)
        self.play(FadeIn(where), Create(line), run_time=0.8)
        self.play(FadeIn(d7, scale=0.5), FadeIn(e7, shift=0.1 * DOWN), run_time=0.8)
        self.play(FadeIn(d8, scale=0.5), FadeIn(e8, shift=0.1 * DOWN), run_time=0.8)
        self.end_scene()
