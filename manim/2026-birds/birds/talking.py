"""Who says what to whom: speech bubbles, thought clouds, and the Lark's
fixed-point story shared by Parts 3 and 4. TUTORIAL.md explains each piece.

The picture rules:
  - the bubble's tail touches the speaker's beak: who speaks;
  - inside the bubble, always a name: a small portrait of a bird; a mystery
    bird with "?" on it while we don't know which; or a description drawn
    with portraits, "f(a)": the bird f answers when told a. No letters;
  - the bubble flies into the listener's head: to whom. An answer goes back to
    whoever asked; when you (the audience) ask, the answer stays on screen;
  - you speak with a short tail down to a "you" tag;
  - every answer is the name of a bird. K, told x, answers with the name of
    "K thinking of x": a Kestrel with a thought cloud holding x. That is a
    bird like any other; answering never changes a bird;
  - a bird asks only the bird whose answer it passes on; anything else, it
    describes. The Lark, told y, tells X "y(y)" without asking y. This is what
    makes the fixed point work: nobody ever has to work out which bird
    "y(y)" is.

EDIT:
  - STEP_BY_STEP: a step given `note=` (a bubble, a reply, a bird coming in)
    waits for your click, and the note is the speaker note from there on. The
    bubble before it stays on screen while you talk; your click sends it
    flying and plays the step. False: no extra clicks; conversations play
    through.
  - PACE stretches the conversations only (SLOW in birds/base.py stretches
    everything). The four TELL_* times are the steps of one bubble, in
    seconds, before SLOW. `speed` > 1 on a single call makes just that call
    faster.
"""

import numpy as np
from manim import *  # noqa: F401,F403

from .bird import Bird
from .theme import *  # noqa: F401,F403
from .ui import F, T, bubble, caption, flash_box

STEP_BY_STEP = True  # EDIT
PACE = 1.0  # EDIT
TELL_APPEAR, TELL_HOLD, TELL_FLY, TELL_BLINK = 1.0, 0.8, 1.1, 0.4  # EDIT
TELL_TIME = TELL_APPEAR + TELL_HOLD + TELL_FLY + TELL_BLINK


def _t(seconds, speed=1.0):
    return seconds * PACE / speed


def _wait(scene, seconds):
    if seconds >= 1 / config.frame_rate:
        scene.wait(seconds)


def click(scene, note):
    """A click before the next animation, if `note` is given (STEP_BY_STEP;
    only in the talk's slides, not in plain Manim scenes)."""
    if STEP_BY_STEP and note is not None and hasattr(scene, "later"):
        scene.beat(note)


# -- names and speech ------------------------------------------------------------
def name_of(mob, height=0.8):
    """A bird's name: a small copy (a portrait) of `mob`, `height` tall."""
    return mob.copy().scale(height / mob.height, scale_stroke=True)


def desc(f, a, height=0.7):
    """A description, drawn: "f(a)", the bird f answers when told a, with
    portraits of f and a. A bird can say it without working out which bird
    it is."""
    size = round(64 * height)
    parts = VGroup(name_of(f, height), T("(", size=size), name_of(a, height), T(")", size=size))
    return parts.arrange(RIGHT, buff=0.08)


def say(speaker, content, at):
    """A speech bubble holding `content`, centred at `at`, its tail at the
    speaker's beak. speaker=None means you: a short tail down to a "you" tag
    (the bubble's third part)."""
    content.move_to(at)
    if speaker is not None:
        return bubble(content, speaker.beak_tip())
    tip = content.get_bottom() + np.array([-0.4, -0.95, 0])
    b = bubble(content, tip)
    b.add(T("you", size=26, color=MUTED).next_to(tip, DOWN, buff=0.08))
    return b


def tell(scene, speaker, listener, content, at, speed=1.0, note=None, also=()):
    """`speaker` says `content` to `listener`: the bubble appears at the
    speaker, stays a moment, flies into the listener's head, and the listener
    blinks. speaker=None is you. `note`: a click first (see click). `also`:
    animations to play while the bubble appears (a new caption, say).
    In the talk's slides the flight waits for whatever comes next, so a click
    right after this bubble shows it while you talk."""
    click(scene, note)
    b = say(speaker, content, at)
    if speaker is None:
        appear = [FadeIn(b, shift=0.4 * UP)]
    else:
        appear = [GrowFromPoint(b, speaker.beak_tip()), speaker.speak(times=2)]
    scene.play(*appear, *also, run_time=_t(TELL_APPEAR, speed))

    def fly():
        go = FadeOut(VGroup(b[0], b[1]), target_position=listener.head.get_center(), scale=0.1)
        rest = [FadeOut(b[2])] if len(b) > 2 else []  # the "you" tag stays behind
        scene.play(go, *rest, run_time=_t(TELL_FLY, speed))
        scene.play(listener.blink(), run_time=_t(TELL_BLINK, speed))

    if hasattr(scene, "later"):
        scene.later(fly, hold=_t(TELL_HOLD, speed))
    else:
        _wait(scene, _t(TELL_HOLD, speed))
        fly()


def reply(scene, speaker, content, at, speed=1.0, note=None, also=()):
    """`speaker` answers you: the bubble grows from its beak and stays on
    screen. Returns the bubble. (To answer a bird, use tell.) `note` and
    `also` as in tell."""
    click(scene, note)
    b = say(speaker, content, at)
    scene.play(GrowFromPoint(b, speaker.beak_tip()), speaker.speak(times=2), *also,
               run_time=_t(TELL_APPEAR, speed))
    _wait(scene, _t(TELL_HOLD, speed))
    return b


# -- thought clouds ----------------------------------------------------------------
def cloud_shape(center, w, h, puffs=9, r=None):
    """An ellipse w by h with `puffs` circles round its edge, as one shape."""
    r = 0.22 * min(w, h) + 0.12 if r is None else r
    core = Ellipse(width=w, height=h).move_to(center)
    bumps = [
        Circle(radius=r).move_to(np.array(center) + [0.5 * w * np.cos(a), 0.5 * h * np.sin(a), 0])
        for a in np.linspace(0, TAU, puffs, endpoint=False)
    ]
    return Union(core, *bumps)


def thought(content, tip, buff=0.3, puffs=9):
    """A thought cloud round `content` (already placed), with a trail of
    shrinking circles towards `tip`. Returns VGroup(shape, content), like bubble()."""
    c = content.get_center()
    w = content.width + 2 * buff
    h = content.height + 2 * buff
    r = 0.22 * min(w, h) + 0.12
    cloud = cloud_shape(c, w, h, puffs, r)
    # the trail starts just outside the cloud, on the line towards `tip`
    tip = np.array(tip)
    d = tip - c
    a = np.arctan2(d[1] / h, d[0] / w)
    edge = c + [0.5 * w * np.cos(a), 0.5 * h * np.sin(a), 0] + r * d / np.linalg.norm(d)
    trail = VGroup(*[
        Circle(radius=rad).move_to(edge + f * (tip - edge))
        for f, rad in [(0.15, 0.15), (0.5, 0.1), (0.85, 0.06)]
    ])
    shape = VGroup(cloud, trail).set_fill(PANEL, 1).set_stroke(FG, 2)
    return VGroup(shape, content)


def heard(bird, *names, height=0.75, side=None):
    """The picture of "`bird` thinking of `names`": the bird with a cloud of
    those names over its head, e.g. K thinking of x. It only builds the
    picture (and groups `bird` into it: pass a copy if the bird is on screen
    and should stay as it is). `side` (UR or UL) overrides where the cloud goes."""
    cards = VGroup(*[name_of(n, height) for n in names]).arrange(RIGHT, buff=0.3)
    if side is None:
        side = UR if bird.facing == 1 else UL
    cards.next_to(bird.head, side, buff=0.75)
    think = thought(cards, bird.head.get_top() + 0.05 * UP)
    group = VGroup(bird, think)
    group.bird, group.think, group.cards = bird, think, cards
    return group


def comes_in(scene, said, new, old=None, speed=1.0, note=None):
    """The bird whose name was just said comes in: the portrait in the bubble
    `said` grows into the bird `new` (already placed). `old`, if given, leaves.
    With `note`, a click first."""
    click(scene, note)
    anims = [ReplacementTransform(said[1], new), FadeOut(said[0])]
    if old is not None:
        anims.append(FadeOut(old, shift=0.8 * LEFT))
    scene.play(*anims, run_time=_t(1.2, speed))


# -- the Lark: a bird fond of X --------------------------------------------------------
# Every position below fits a screen with the Lark on the left at LARK_SPOT,
# X at X_SPOT (facing left), and the top strip free. EDIT them together.
X_SPOT = [4.6, 1.3, 0]
LARK_SPOT = [-5.0, -0.3, 0]


def x_bird(label, color):
    """The bird X of the fixed-point story, at its place, facing the Lark."""
    return Bird(label, color, height=1.8).move_to(X_SPOT).turn_around()


def gold_bird():
    """The answer nobody can name: drawn, not lettered."""
    return Bird("", BOX_COL)


def lark_thinking_of(scene, x, speed=1.0, notes=()):
    """You tell a Lark X; it answers with the name of "a Lark thinking of X",
    and that bird comes in at LARK_SPOT (the plain Lark leaves). Returns it,
    a `heard` group: `.bird` is the Lark, `.think` its cloud. `notes`: up to
    three stops (tell, answer, comes in)."""
    n = list(notes) + [None] * 3
    lark = Bird("L", L_COL, height=2.0).move_to(LARK_SPOT)
    scene.play(GrowFromCenter(lark), run_time=_t(0.6, speed))
    tell(scene, None, lark, name_of(x), at=[-2.6, 2.0, 0], speed=speed, note=n[0])
    d = heard(Bird("L", L_COL, height=2.0).move_to(LARK_SPOT), x)
    said = reply(scene, lark, name_of(d, 1.3), at=[-2.0, 1.7, 0], speed=speed, note=n[1])
    comes_in(scene, said, d, old=lark, speed=speed, note=n[2])
    return d


def fond_eq(x, answer=None, size=60):
    """The picture-formula '(bird) = X((bird))': X is fond of that bird."""
    h = 0.75 * size / 60
    a1 = name_of(answer or gold_bird(), h)
    a2 = name_of(answer or gold_bird(), h)
    parts = VGroup(a1, T("=", size=size), F(f"{x.label}(", {x.label: x.bird_color}, size=size), a2, T(")", size=size))
    return parts.arrange(RIGHT, buff=0.15)


def d_hears_d(scene, x, d=None, answer=None, speed=1.0, notes=(), clear=None):
    """The fixed point, told by birds. A Lark thinking of X hears its own name.
    Whatever bird it answers, paint it gold. By its rule it tells X "what I
    answer when told my own name": the gold bird, described, never worked out.
    X answers some bird, and the Lark passes it on as its answer. But its
    answer is the gold bird: so X, told the gold bird, answers the gold bird.

    `x`: the bird X, already on screen at X_SPOT (use x_bird).
    `d`: a Lark thinking of X already on screen at LARK_SPOT, or None to make
    one first (lark_thinking_of, without stops).
    `answer`: the bird nobody can name (default: the gold bird).
    `notes`: speaker notes for up to eight stops, in order: own name, gold, the
    description to X, X answers, passed on, same bird, tell X, fond. None (or
    a short list) plays that step on without a stop.
    `clear`: anything left from before, faded out as the story starts.
    Leaves on screen, and returns: X's last answer, the gold legend, the caption."""
    xn = x.label
    if answer is None:
        answer, paint, it = gold_bird(), "paint it gold", "the gold bird"
    else:
        paint, it = f"call it {answer.label}", answer.label
    n = list(notes) + [None] * 8

    def swap(text, size=30):
        """Animations: the old caption goes, this one comes."""
        new = caption(text, size=size)
        new.is_caption = True
        old = [m for m in scene.mobjects if getattr(m, "is_caption", False)]
        if not old:
            return [], [FadeIn(new)]
        # the old one fades in the first half, the new one in the second: no overlap
        return [FadeOut(*old, rate_func=lambda t: min(1, 2 * t))], [FadeIn(new, rate_func=lambda t: max(0, 2 * t - 1))]

    def captioned(text):
        out, inn = swap(text)
        return out + inn

    if d is None:
        d = lark_thinking_of(scene, x, speed)
    lark = d.bird
    mystery = Bird("?", x.bird_color)  # X's answer, before we know which bird it is

    # 1. tell it its own name
    also = captioned("Now tell this bird its own name.")
    if clear is not None:
        also.append(FadeOut(clear))
    tell(scene, None, lark, name_of(d, 1.3), at=[0.0, 1.3, 0], speed=speed, note=n[0], also=also)

    # 2. whatever it answers, paint it gold: gold = (Lark)((Lark))
    click(scene, n[1])
    legend = VGroup(name_of(answer, 0.8), T("=", size=48), desc(d, d, 1.0)).arrange(RIGHT, buff=0.2)
    legend.to_edge(UP, buff=0.3)
    scene.play(FadeIn(legend, shift=0.2 * DOWN), *captioned(f"It will answer some bird. Whichever it is, {paint}."),
               run_time=_t(1.0, speed))

    # 3. its rule: tell X "what I answer when told my own name". Described, not worked out
    tell(scene, lark, x, desc(d, d, 1.0), at=[0.5, 0.1, 0], speed=speed, note=n[2],
         also=captioned(f"It tells {xn} “what I answer when told my own name”: {it}.")
         + [flash_box(legend[2], run_time=_t(1.2, speed))])

    # 4. X answers some bird; it passes that on to you
    tell(scene, x, lark, name_of(mystery, 0.9), at=[2.0, 1.7, 0], speed=speed, note=n[3],
         also=captioned(f"{xn} answers some bird, and ours passes it on to you."))
    out = reply(scene, lark, name_of(mystery, 0.9), at=[-1.2, 0.0, 0], speed=speed, note=n[4])

    # 5. but its answer to its own name is the gold bird
    click(scene, n[5])
    known = say(lark, name_of(answer, 0.9), at=[-1.2, 0.0, 0])
    scene.play(Transform(out, known), flash_box(legend, run_time=_t(1.2, speed)),
               *captioned(f"But we asked for its answer to its own name: {it}!"), run_time=_t(1.2, speed))

    # 6. so X, told that bird, answers that bird
    click(scene, n[6])
    scene.play(FadeOut(VGroup(d, out)), *captioned(f"So {xn}, told {it}, answers {it}: {xn} is fond of it."),
               run_time=_t(0.8, speed))
    tell(scene, None, x, name_of(answer, 0.9), at=[1.4, 1.4, 0], speed=speed)
    last = reply(scene, x, name_of(answer, 0.9), at=[1.6, -0.4, 0], speed=speed, note=n[7])
    end = [m for m in scene.mobjects if getattr(m, "is_caption", False)]
    return VGroup(last, legend, *end)


__all__ = [
    "STEP_BY_STEP", "PACE", "TELL_TIME", "click", "name_of", "desc", "say", "tell", "reply",
    "cloud_shape", "thought", "heard", "comes_in", "X_SPOT", "LARK_SPOT", "x_bird", "gold_bird",
    "lark_thinking_of", "fond_eq", "d_hears_d",
]
