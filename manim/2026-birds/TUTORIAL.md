# Talking birds: who says what, to whom

How the birds in this talk talk, and how to build it yourself. The talk
already uses everything here: `birds/talking.py` and `birds/bird.py` hold the
finished code. The lessons rebuild it step by step, in a practice copy, with
exercises of increasing difficulty. Every exercise has hints, a check, and a
folded solution; all the solutions have been rendered and checked.

What the pictures do:

- a speech bubble shows **what** is said, its tail shows **who** says it, and
  its flight shows **to whom**;
- every answer is **the name of a bird**, drawn as a small portrait. A bird
  we don't know yet is a mystery bird with "?" on it. A bird can also be
  named by a **description**, drawn with portraits: [y]([y]), "the bird y
  answers when told y". No letters like s;
- K, told x, answers with the name of **"K thinking of x"**: a Kestrel with a
  thought cloud holding x. That bird is K(x), and it can be called in and
  told y like any other bird;
- the bird in the fixed-point story is **a Lark thinking of X**: a bird that
  does the Mockingbird's job and asks X about the result. No box, no copying
  machine;
- **a bird asks only the bird whose answer it passes on**; anything else, it
  describes without working it out. That is what makes the fixed point
  true (Lesson 9);
- each step of a conversation waits for the speaker's click, with the bubble
  still on screen;
- the Kestrel scene states the rule before asking the audience anything.

Contents: [The picture rules](#the-picture-rules) ·
[0 Practice copy](#lesson-0-a-practice-copy) ·
[1 Bubbles](#lesson-1-what-is-said-is-a-name) ·
[2 Facing](#lesson-2-birds-that-face-both-ways) ·
[3 Telling](#lesson-3-telling-and-replying) ·
[3b Clicks](#lesson-3b-one-click-per-step) ·
[4 Clouds](#lesson-4-thought-clouds) ·
[5 K thinking of x](#lesson-5-k-answers-with-the-name-of-a-bird) ·
[6 K(x) told y](#lesson-6-kx-told-y-says-x) ·
[7 Answers](#lesson-7-answers-go-back-to-whoever-asked) ·
[8 M(M)](#lesson-8-mm-is-two-mockingbirds-talking) ·
[9 The Lark](#lesson-9-the-lark-and-a-bird-fond-of-x) ·
[In the talk](#where-it-all-is-in-the-talk) ·
[Pitfalls](#appendix-pitfalls-and-cheat-sheet)

---

## The picture rules

Every scene follows these. They are also at the top of `birds/talking.py`.

| In the forest | On screen |
|---|---|
| Who speaks | The bubble's tail touches the speaker's beak, and the beak moves. |
| What is said | Always a **name**: a small portrait of a bird inside the bubble. A bird we don't know yet is a mystery bird, `Bird("?", ...)`. A description is drawn with portraits, [f]([a]): the bird f answers when told a. Never a letter. The bird itself never moves. |
| To whom | The bubble flies into the listener's head, and the listener blinks. |
| You (the audience) speak | The bubble rises into view, with a short tail down to a small "you". |
| An answer | Goes back to whoever asked. When you asked, it stays on screen. |
| A bird thinking of names | A thought cloud over its head, holding the names. It is a bird like any other. |
| K, told x | Answers with the name of "K thinking of x": a portrait of K *with* its cloud. Then that bird comes in: the portrait grows into the bird. That bird is K(x). |
| Answering | Never changes a bird. K(x), told y, says x, and is still K(x). |
| Asking | A bird asks only the bird whose answer it passes on. Anything else, it describes: the Lark, told y, tells X [y]([y]) and never asks y. |
| Pace | Each step waits for the speaker's click; the bubble before it stays on screen meanwhile. `SLOW` in `birds/base.py` stretches every animation, `PACE` in `birds/talking.py` the conversations. |

The rule behind all of them is that **only names travel, and every answer is
a name**. The first version of the talk broke it: x itself was pushed into a
slot under K, and D was a box where M "copied" things. That is why "the bird
that has heard x" was hard to see as a bird.

Six more decisions that every lesson follows:

- **Ask only what the rules let them answer.** A hands-up question comes
  after the rule it tests. The Kestrel used to ask "What has K answered so
  far?" before anyone knew what K does.
- **The forest has many birds of each kind**, but never say "infinitely
  many" on stage. Draw a second Mockingbird without comment, and say "a
  Mockingbird" rather than "the Mockingbird". Lesson 8 needs this.
- **The fixed-point bird must be explainable in the forest's own terms.** "A
  Mockingbird that works for X" is; a box with a copier, or a bird with a
  forest inside it, is not (Lesson 9).
- **No letters for birds.** "Call its answer s" asks the audience to juggle a
  variable while watching birds. A gold bird they can point at does the same
  job (Lesson 9).
- **The speaker sets the pace.** The audience has to see each bubble, read
  what is in it, and then watch where it goes, while you explain it. No fixed
  speed does that: the first version ran each conversation on its own and
  was "way too fast", and so was the second, at 3.3 seconds a bubble. Now
  every step waits for a click (Lesson 3b).
- **Describe, don't work out.** The fixed-point story must not make a bird
  wait for an answer that never comes. A bird describes what it doesn't need
  to know (Lesson 9).

---

## Lesson 0: a practice copy

The talk already contains the finished code, so practise in a copy of the
first version (commit `a18d6ec`, before the bubbles). It lives outside the
website, so nothing you try gets published.

```zsh
mkdir -p ~/birds-practice
git -C ~/dcastrop.github.io archive a18d6ec manim/2026-birds/birds manim/2026-birds/scenes \
  | tar -x -C ~/birds-practice --strip-components=2
cd ~/birds-practice
```

In the copy:

1. Create `birds/talking.py` with just this header. The lessons fill it in.

   ```python
   """Who says what to whom: speech bubbles and thought clouds.
   Built step by step in TUTORIAL.md."""

   import numpy as np
   from manim import *  # noqa: F401,F403

   from .theme import *  # noqa: F401,F403
   from .ui import T, bubble
   ```

2. Add one line at the end of `birds/__init__.py`:

   ```python
   from .talking import *  # noqa: F401,F403
   ```

3. Create `scenes/lab.py`. All your exercises go here; the talk's own scenes in
   the copy stay as they were.

   ```python
   """Practice scenes for TUTORIAL.md. Not part of the talk: the Makefile ignores them."""

   import sys
   from pathlib import Path

   sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
   from birds import *  # noqa: E402,F403
   ```

**Run things** with a memory cap (your global rule; the cap is well below what
this machine has free):

```zsh
cap() { systemd-run --user --scope -q -p MemoryMax=3G -p MemorySwapMax=0 "$@"; }
M=~/.venvs/manim-birds/bin/manim

cap $M -s -ql scenes/lab.py Ex1     # a still: media/images/lab/Ex1_ManimCE_v0.22.1.png
cap $M -pql scenes/lab.py Ex3       # a 480p video, opened in your player
cap $M -pql -n 4,6 scenes/lab.py Ex3   # only animations 4 to 6: quick to re-check one step
```

Use a shell function as above, not `C="systemd-run ..."; $C manim ...`. zsh
does not split `$C` into words, so that runs a command called
`systemd-run --user ...`, which does not exist.

**Placing things.** The screen is about 14.2 wide and 8 tall, centred at
(0, 0). While you place things, put a grid behind them and delete it after:

```python
self.add(NumberPlane().set_opacity(0.25))
```

---

## Lesson 1: what is said is a name

**Ideas.**

- A name is a picture of a bird, so a name is a *copy* of the bird, scaled
  down.
- `mob.copy()` gives an independent copy.
- `scale(f, scale_stroke=True)` also thins the outlines. Without it, a tiny
  bird keeps full-width outlines and looks blotchy.
- `bubble(content, tip)` in `birds/ui.py` draws a speech bubble round
  `content`, which must already be in place, with its tail at the point
  `tip`. It returns `VGroup(shape, content)`.

### Exercise 1 (warm-up): a still of x saying "y"

**Goal.** In `talking.py`, write `name_of(mob, height=0.8)`, which returns a
copy of `mob` that is `height` tall. In `lab.py`, write a scene `Ex1` that
shows:

- bird x on the left;
- bird y on the right;
- a bubble with y's name in it, its tail on x's beak.

**Hints.**

- `height / mob.height` is the scale factor.
- The front of the beak is `x.beak_top.get_right()`.
- Place the name with `.move_to([x, y, 0])` *before* calling `bubble`.

**Check.** `cap $M -s -ql scenes/lab.py Ex1`. You should see x with a bubble
holding a small grey bird labelled y, the tail ending at x's beak, and the
big y bird standing apart.

<details><summary>Solution</summary>

```python
# talking.py
def name_of(mob, height=0.8):
    """A bird's name: a small copy (a portrait) of `mob`, `height` tall."""
    return mob.copy().scale(height / mob.height, scale_stroke=True)
```

```python
# lab.py
class Ex1(Scene):
    def construct(self):
        x = Bird("x", ANY_COL, height=2.4).move_to([-3, -0.5, 0])
        y = Bird("y", ANY2_COL).move_to([4, -1, 0])
        b = bubble(name_of(y, 0.9).move_to([0.2, 1.6, 0]), x.beak_top.get_right())
        self.add(x, y, b)
```
</details>

---

## Lesson 2: birds that face both ways

When two birds talk, they face each other, so we need a bird that faces
left.

**Ideas.**

- `mob.flip(UP)` mirrors a mobject left-to-right, about the vertical axis
  through its centre. The axis you pass is the one it turns *about*.
- A mirrored bird has a mirrored letter, so flip the letter back.
- After a flip, "the front of the beak" is on the left, and opening the beak
  is a turn the other way. Code that asks "which way?" needs to know, so the
  bird records it in an attribute: `self.facing = 1` (right) or `-1` (left).
- If a bird turns round *during* a scene, with
  `Transform(bird, bird.copy().turn_around())`, the `Transform` copies the
  points but not your Python attributes. Set `bird.facing = -bird.facing`
  yourself afterwards, or `beak_tip()` points at the wrong end.

### Exercise 2a: turn round, and find the beak

**Goal.** In `birds/bird.py`, inside `class Bird`:

1. at the end of `__init__`, set `self.facing = 1`;
2. add `turn_around(self)`, which flips the bird, flips the letter back,
   updates `facing`, and returns `self` (so `Bird(...).move_to(...).turn_around()`
   chains);
3. add `beak_tip(self)`, which returns the front of the beak, whichever way
   the bird faces.

Then write a still `Ex2a`:

- x faces right, and K faces left;
- both beaks are open: `bird.beak_bot.rotate(angle, about_point=bird.hinge.get_center())`;
- a small red `Dot(bird.beak_tip(), color=NOT_COL)` marks each beak tip.

**Hints.**

- A bird with no label (`Bird()`) still has a `letter`, but it is an empty
  group, so check `if self.label:` first.
- Find the angle by trying: -0.55 opens a right-facing beak. Which sign opens
  a left-facing one?

**Check.**

- The letter on K reads correctly.
- Both lower beaks hang *down*.
- Each red dot is at the front of its beak.

<details><summary>Solution</summary>

```python
# bird.py, last line of __init__
        self.facing = 1  # 1: beak to the right; -1: beak to the left

# bird.py, new methods
    def turn_around(self):
        """Face the other way. The letter is flipped back so it still reads."""
        self.flip(UP)
        if self.label:
            self.letter.flip(UP)
        self.facing = -self.facing
        return self

    def beak_tip(self):
        """The point a speech bubble's tail should touch."""
        return self.beak_top.get_right() if self.facing == 1 else self.beak_top.get_left()
```

```python
# lab.py
class Ex2a(Scene):
    def construct(self):
        x = Bird("x", ANY_COL, height=3).move_to([-3, 0, 0])
        k = Bird("K", K_COL, height=3).move_to([3, 0, 0]).turn_around()
        for bird in (x, k):
            bird.beak_bot.rotate(-0.55 * bird.facing, about_point=bird.hinge.get_center())
            self.add(bird, Dot(bird.beak_tip(), color=NOT_COL))
```
</details>

### Exercise 2b: fix `speak()`

**Goal.** `Bird.speak()` rotates the lower beak by -0.55 and back. On a
left-facing bird that opens it *upwards*, through the top beak. Fix it using
what you learnt in 2a. Test it with a scene `Ex2b`: x and a turned-round K
facing each other, `self.play(x.speak(times=2), k.speak(times=2))`.

**Check.** `cap $M -pql scenes/lab.py Ex2b`: both beaks open downwards.

<details><summary>Solution</summary>

```python
    def speak(self, times=1, run_time=0.5):
        """Open and close the beak `times` times."""
        anims = []
        a = -0.55 * self.facing  # opening is clockwise only for a right-facing bird
        for _ in range(times):
            p = self.hinge.get_center()
            anims += [
                Rotate(self.beak_bot, angle=a, about_point=p, run_time=run_time / 2),
                Rotate(self.beak_bot, angle=-a, about_point=p, run_time=run_time / 2),
            ]
        return Succession(*anims)
```

```python
# lab.py
class Ex2b(Scene):
    def construct(self):
        x = Bird("x", ANY_COL, height=3).move_to([-3, 0, 0])
        k = Bird("K", K_COL, height=3).move_to([3, 0, 0]).turn_around()
        self.add(x, k)
        self.play(x.speak(times=2), k.speak(times=2))
```
</details>

From now on, use `beak_tip()` everywhere you used `beak_top.get_right()`.

---

## Lesson 3: telling and replying

Now the bubble moves: it appears at the speaker, stays long enough to read,
and flies to the listener.

**Ideas.**

- `GrowFromPoint(mob, point)`: the bubble grows out of the beak.
- `scene.wait(t)` holds the picture still for `t` seconds. This is the step
  that makes a bubble readable: without it, the bubble starts to fly the
  moment it has appeared.
- `FadeOut(mob, target_position=p, scale=0.1)`: it shrinks into point `p`
  while fading. Point it at the listener's head and the name is *heard*.
- `bird.blink()` is the listener's "got it".
- Animations passed to the same `self.play(...)` run together; separate
  `play` calls run one after the other.
- **Timing lives in one place.** Name the four steps (appear, hold, fly,
  blink) as constants, and multiply every time by `PACE`. When the talk is
  too fast or too slow, you change one number. Give the helpers a `speed`
  argument as well, and divide by it: Lesson 8 needs single calls that go
  faster and faster.
- **You need a tail too.** You are not on screen, so your bubble gets a short
  tail down to a small "you". A tail all the way to the bottom of the screen
  looks natural at first, but it crosses every bird and caption below it.
  `VGroup.add` makes the tag a third part of the bubble, after the shape and
  the content.
- **An answer to you stays.** When a bird answers you, the bubble grows and
  stays on screen, so you can talk about it. That is `reply`.

### Exercise 3: `say`, `tell` and `reply`

**Goal.** In `talking.py`, write:

- `say(speaker, content, at)`, which returns a bubble holding `content`,
  centred at `at`, with the tail at `speaker.beak_tip()`. If `speaker` is
  `None`, the speaker is you: a short tail down from the bubble, and a "you"
  under its tip;
- `tell(scene, speaker, listener, content, at, speed=1.0)`, which plays four
  steps:
  1. the bubble appears, growing from the beak while the beak moves (yours
     fades in, rising slightly: `FadeIn(b, shift=0.4 * UP)`);
  2. it stays;
  3. it flies into the listener's head (the "you" just fades where it is);
  4. the listener blinks;
- `reply(scene, speaker, content, at, speed=1.0)`, which grows the bubble from
  the beak, holds, and returns it, leaving it on screen.

Then write scene `Ex3`: you tell x "y", and x replies with a mystery bird,
`Bird("?", X_COL)`. This is the forest's one rule, as the talk shows it in
`Forest`.

**Hints.**

- For you, a tip of `content.get_bottom() + [-0.4, -0.95, 0]` gives a short
  tail; `T("you", size=26, color=MUTED).next_to(tip, DOWN, buff=0.08)` is the
  tag. `bubble()` already draws its tail from the bottom edge when the tip is
  below the box.
- To fly only the shape and the content, wrap them:
  `FadeOut(VGroup(b[0], b[1]), target_position=...)`.
- `scene.wait()` complains about anything shorter than one frame, which a
  high `speed` can produce. A tiny helper that skips such a wait keeps it
  quiet.
- `tell` is a plain function that calls `scene.play`; it does not need to be
  a method.

**Check.**

- A bubble with a "you" under it rises, stays still for a moment, slides into
  x's head, and x blinks.
- Then x's beak moves and its answer grows out of it, and stays.

<details><summary>Solution</summary>

```python
# talking.py
PACE = 1.0  # 2 = every conversation twice as slow
TELL_APPEAR, TELL_HOLD, TELL_FLY, TELL_BLINK = 1.0, 0.8, 1.1, 0.4
TELL_TIME = TELL_APPEAR + TELL_HOLD + TELL_FLY + TELL_BLINK


def _t(seconds, speed=1.0):
    return seconds * PACE / speed


def _wait(scene, seconds):
    if seconds >= 1 / config.frame_rate:
        scene.wait(seconds)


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


def tell(scene, speaker, listener, content, at, speed=1.0):
    """`speaker` says `content` to `listener`: the bubble appears at the
    speaker, stays a moment, flies into the listener's head, and the listener
    blinks. speaker=None is you."""
    b = say(speaker, content, at)
    if speaker is None:
        scene.play(FadeIn(b, shift=0.4 * UP), run_time=_t(TELL_APPEAR, speed))
    else:
        scene.play(GrowFromPoint(b, speaker.beak_tip()), speaker.speak(times=2), run_time=_t(TELL_APPEAR, speed))
    _wait(scene, _t(TELL_HOLD, speed))
    fly = FadeOut(VGroup(b[0], b[1]), target_position=listener.head.get_center(), scale=0.1)
    rest = [FadeOut(b[2])] if len(b) > 2 else []  # the "you" tag stays behind
    scene.play(fly, *rest, run_time=_t(TELL_FLY, speed))
    scene.play(listener.blink(), run_time=_t(TELL_BLINK, speed))


def reply(scene, speaker, content, at, speed=1.0):
    """`speaker` answers you: the bubble grows from its beak and stays on
    screen. Returns the bubble. (To answer a bird, use tell.)"""
    b = say(speaker, content, at)
    scene.play(GrowFromPoint(b, speaker.beak_tip()), speaker.speak(times=2), run_time=_t(TELL_APPEAR, speed))
    _wait(scene, _t(TELL_HOLD, speed))
    return b
```

```python
# lab.py
class Ex3(Scene):
    def construct(self):
        x = Bird("x", ANY_COL, height=2.4).move_to([-3, -0.5, 0])
        y = Bird("y", ANY2_COL)
        self.add(x)
        tell(self, None, x, name_of(y), at=[0.5, 1.5, 0])
        reply(self, x, name_of(Bird("?", X_COL)), at=[0.5, 1.6, 0])
```
</details>

**How slow?** At `PACE = 1`, one `tell` takes 3.3 seconds. That felt slow
while writing it, and was still far too fast for a room that has to read
each bubble while you talk about it. No speed fixes that, which is why the
talk waits for a click at every step (Lesson 3b). Keep `PACE` for the
parts that play on their own.

**Pitfall worth knowing.** `blink()` and `hop()` in `bird.py` use
`Transform(part, a_copy)`, not `part.animate...`. Inside a `Succession`, every
`.animate` target is computed when the `Succession` is built, from the
*starting* state, so "close then open" would compute both targets from the
open eye.

---

## Lesson 3b: one click per step

On a projector, any fixed pace is wrong: too fast while you explain, too slow
when you don't. So in the talk, each step of a conversation waits for your
click, and the bubble before it stays on screen while you talk. This lesson
is about the talk's slides (manim-slides), so its scene is a `BirdSlide`.

**Ideas.**

- `self.next_slide(notes=...)` (the talk's `self.beat(...)`) ends a slide:
  the presentation stops there until you click.
- What should the paused frame show? The bubble, with its tail on the
  speaker's beak: who says what. Your click then shows to whom: it flies.
- So a bubble's flight is **kept** until the next animation, and played just
  before it: `later(f, hold)`. If no slide started in between, it waits
  `hold` first, so a conversation without clicks plays as in Lesson 3.
- **The trap.** `self.wait()` is really `self.play(Wait(...))`, and
  `next_slide` itself calls `wait` before it ends the slide. If the kept
  flight ran on a `Wait`, it would play *before* the pause, and the paused
  frame would show no bubble. So the override of `play` lets a lone `Wait`
  through without playing the kept flight.
- `note=` on `tell` and `reply` means "a click before this step". The note is
  the speaker note of the slide that the click starts, so write it about
  what that slide shows.
- `also=` plays a few more animations together with the bubble's
  appearance, such as a new caption.
- **One knob for everything.** The same `play` override multiplies every run
  time by `SLOW`. If `play` was given `run_time=`, scale that; if not, scale
  each animation's own. An `AnimationGroup` (such as `Succession` or
  `LaggedStart`) stretches as a whole when its `run_time` grows.

### Exercise 3b (stretch)

**Goal.**

1. In `birds/base.py`, give `BirdSlide`:
   - a counter of slides started, raised in `next_slide`;
   - `later(f, hold=0.0)` and `flush()`;
   - a `play` that flushes first, except for a lone `Wait`, and scales run
     times by `SLOW`.
2. In `talking.py`, write `click(scene, note)`, and give `tell` and `reply`
   the arguments `note=None` and `also=()`. In a plain `Scene` (no `later`),
   everything must work as before.
3. Write `Ex3b(BirdSlide)`: you tell x "y" (with a note), and x replies with
   a mystery bird (with a note).

**Hints.**

- `hasattr(scene, "later")` tells a `BirdSlide` from a plain `Scene`.
- `prepare_animation(a)` (from `manim.animation.animation`) turns
  `mob.animate...` into a real animation, so it has a `run_time` to scale.
- Store the slide count with the kept flight. When you flush, compare it with
  the current count.

**Check.** `cap $M -ql scenes/lab.py Ex3b`, then
`~/.venvs/manim-birds/bin/manim-slides present Ex3b`. The first stop shows
your bubble beside x. At your click, it flies into x's head, x blinks, and
x's answer grows.

<details><summary>Solution</summary>

```python
# base.py
from manim import FadeOut, MovingCameraScene, Wait, config
from manim.animation.animation import prepare_animation
from manim_slides import Slide

SLOW = 1.5  # EDIT


class BirdSlide(Slide):
    # ... in __init__, after the existing lines:
        self._later = None
        self._stops = 0  # slides started so far: has anyone clicked since?

    def next_slide(self, *args, **kwargs):
        self._stops += 1
        super().next_slide(*args, **kwargs)

    def later(self, f, hold=0.0):
        """Play `f()` just before the next animation; if no slide started in
        between (no click), wait `hold` seconds first."""
        self.flush()
        self._later = (f, self._stops, hold)

    def flush(self):
        if self._later is None:
            return
        f, stops, hold = self._later
        self._later = None
        if stops == self._stops and hold * SLOW >= 1 / config.frame_rate:
            self.wait(hold)
        f()

    def play(self, *args, **kwargs):
        # a wait (also the one next_slide makes) must not release a kept
        # animation: it would play before the pause instead of after it
        if not (len(args) == 1 and isinstance(args[0], Wait)):
            self.flush()
        if SLOW != 1:
            if "run_time" in kwargs:
                kwargs["run_time"] *= SLOW
            else:
                args = [prepare_animation(a) for a in args]
                for a in args:
                    a.run_time *= SLOW
        super().play(*args, **kwargs)
```

```python
# talking.py
STEP_BY_STEP = True  # False: no extra clicks


def click(scene, note):
    """A click before the next animation, if `note` is given (STEP_BY_STEP;
    only in the talk's slides, not in plain Manim scenes)."""
    if STEP_BY_STEP and note is not None and hasattr(scene, "later"):
        scene.beat(note)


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
```

```python
# lab.py
class Ex3b(BirdSlide):
    def construct(self):
        x = Bird("x", ANY_COL, height=2.4).move_to([-3, -0.5, 0])
        y = Bird("y", ANY2_COL)
        self.add(x)
        tell(self, None, x, name_of(y), at=[0.5, 1.5, 0], note="- you tell x: y")
        reply(self, x, name_of(Bird("?", X_COL)), at=[0.5, 1.6, 0], note="- x answers some bird")
```
</details>

Where to put the clicks is a choice about the talk, not about code: the
talk's explanatory conversations (`Forest`, `Kestrel`, `Mockingbird`, the
Lark) click at every step; Part 4's replays click only at the four moments
worth talking over; `MockingLoop` doesn't click at all once it speeds up.

---

## Lesson 4: thought clouds

A speech bubble means "said". A thought cloud means "on its mind".

**Ideas.**

- A cloud is an ellipse with circles (puffs) round its edge. The point at
  angle `a` on an ellipse of width `w` and height `h` centred at `c` is
  `c + [w/2·cos a, h/2·sin a, 0]`.
- `np.linspace(0, TAU, n, endpoint=False)` gives `n` evenly spaced angles.
- `Union(a, b, c, ...)` merges shapes into one outline, so the puffs don't
  draw lines over each other.
- A thought cloud has no tail. It has a trail of three shrinking circles
  pointing at the thinker's head.

### Exercise 4a: a cloud shape

**Goal.** Write `cloud_shape(center, w, h, puffs=9, r=None)`, the union of
an ellipse and `puffs` circles of radius `r` on its edge. If `r` is `None`,
use `0.22 * min(w, h) + 0.12`, which looks right at the sizes we use.

**Check.** Add `cloud_shape(ORIGIN, 4, 2).set_stroke(FG, 2)` to a scene: you
should see one bumpy outline, with no circles drawn inside it.

### Exercise 4b: `thought(content, tip)`

**Goal.** Like `bubble`, `thought(content, tip, buff=0.3, puffs=9)` takes
content that is already placed and returns `VGroup(shape, content)`. The
cloud fits round the content, with `buff` to spare. The trail starts just
outside the cloud, on the line towards `tip`. Fill it with `PANEL` and give
it an `FG` outline.

Write a still `Ex4`:

- K with x on its mind: a cloud with x's name, trailing down to K's head;
- elsewhere, a cloud with two names, x and y, side by side.

**Hints.**

- `VGroup(name_of(x), name_of(y)).arrange(RIGHT, buff=0.3)` puts the two
  names side by side.
- Where does the line from the centre towards `tip` leave the ellipse? Squash
  the problem into a circle: `a = arctan2(dy / h, dx / w)` gives the angle of
  the exit point, and that point is `c + [w/2·cos a, h/2·sin a, 0]`. Then step
  out by `r` more, so the trail starts outside the puffs.
- The trail circles have radii 0.15, 0.1 and 0.06. Put them at 15%, 50% and
  85% of the way from that edge point to `tip`.

**Check.** The clouds look like comic-strip thought clouds, and the trails
point at what they should.

<details><summary>Solution</summary>

```python
# talking.py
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
```

```python
# lab.py
class Ex4(Scene):
    def construct(self):
        k = Bird("K", K_COL, height=2.4).move_to([-3, -1.2, 0])
        x, y = Bird("x", ANY_COL), Bird("y", ANY2_COL)
        one = thought(name_of(x).move_to([-1.2, 2.0, 0]), k.head.get_top())
        two = VGroup(name_of(x), name_of(y)).arrange(RIGHT, buff=0.3).move_to([3.5, 2.2, 0])
        self.add(k, one, thought(two, [3.5, -1, 0]))
```
</details>

---

## Lesson 5: K answers with the name of a bird

This is the point of the whole change. Tell K x, and K answers, like every
bird: with **the name of a bird**. Which bird? "K thinking of x": a Kestrel
with x in a thought cloud. That bird is K(x). It is not "K with a slot
filled", and it is not "K still waiting". It is a bird, so it can be called
in and told things (Lesson 6). Lesson 9 depends on it: the fixed-point bird
is a Lark thinking of X.

**Ideas.**

- A `VGroup` can stand for one thing on screen: move, scale or copy the group
  and everything in it goes along.
- You can hang attributes on a `VGroup` (`group.bird = ...`). Code that gets
  the group back can then find its parts by name instead of by index.
- The name of "K thinking of x" is `name_of(group)`: a small portrait of K
  *with* its cloud. A name with a name inside it is the visual form of
  "K(x) is a bird".
- K's answer is only a name. To tell that bird something, it must be on
  stage, so the bird **comes in**: `ReplacementTransform(said[1], new)` grows
  the portrait in the bubble into the bird itself, while the bubble fades.
- `heard` builds the picture and puts the bird you pass *into* the group. Pass
  a new `Bird`, or `k.copy()`, not the K on screen, or K jumps into the new
  picture.

### Exercise 5: `heard` and `comes_in`

**Goal.** Write two helpers.

- `heard(bird, *names, height=0.75, side=None)` returns `VGroup(bird, cloud)`
  with the names in the cloud, and the attributes `.bird`, `.think` (the
  whole cloud) and `.cards` (the names). The cloud sits above the head, on the
  side the bird faces, unless `side` (UR or UL) says otherwise.
- `comes_in(scene, said, new, old=None, speed=1.0)`: the portrait in the
  bubble `said` grows into the bird `new`, which is already in place. If
  `old` is given, that bird leaves (Lesson 9 needs this).

Write scene `Ex5`:

1. K on the left. You tell K "x";
2. K replies with the name of "K thinking of x";
3. that bird comes in, on the right, and "K(x)" is written under it.

**Hints.**

- `cards.next_to(bird.head, UR if bird.facing == 1 else UL, buff=0.75)`.
- Build the new bird before K replies, because the reply holds its portrait:
  `kx = heard(Bird("K", K_COL, height=2.4).move_to([2.4, -1.0, 0]), x, side=UL)`.
  With `side=UL` its cloud leans towards the middle of the screen.

**Check.** You see K reply with a tiny K under a tiny cloud. That tiny K
then grows into a full-size K with a cloud holding x, while the bubble
disappears.

<details><summary>Solution</summary>

```python
# talking.py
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


def comes_in(scene, said, new, old=None, speed=1.0):
    """The bird whose name was just said comes in: the portrait in the bubble
    `said` grows into the bird `new` (already placed). `old`, if given, leaves."""
    anims = [ReplacementTransform(said[1], new), FadeOut(said[0])]
    if old is not None:
        anims.append(FadeOut(old, shift=0.8 * LEFT))
    scene.play(*anims, run_time=_t(1.2, speed))
```

```python
# lab.py
class Ex5(Scene):
    def construct(self):
        k = Bird("K", K_COL, height=2.4).move_to([-4.4, -1.0, 0])
        x = Bird("x", ANY_COL)
        self.add(k)
        tell(self, None, k, name_of(x), at=[-1.6, 1.4, 0])
        # K's answer: the name of "K thinking of x", a bird not on screen yet
        kx = heard(Bird("K", K_COL, height=2.4).move_to([2.4, -1.0, 0]), x, side=UL)
        said = reply(self, k, name_of(kx, 1.4), at=[-1.4, 1.2, 0])
        # that bird comes in
        comes_in(self, said, kx)
        self.play(Write(F("K(x)", {"K": K_COL}, size=44).next_to(kx.bird, DOWN, buff=0.25)))
```
</details>

The talk's `comes_in` also takes `note=`, a click before the bird comes in
(Lesson 3b).

---

## Lesson 6: K(x), told y, says x

Now tell K(x) y. The rule says K(x)(y) = x, so it answers x: **the x on its
mind becomes what it says**. And then? Nothing happens to it. Answering never
changes a bird: K(x) is still K(x), cloud and all, and told z it would say x
again.

**Ideas.**

- `TransformFromCopy(a, b)` morphs a copy of `a` into `b` and leaves `a`
  where it was. Here `a` is the x in the cloud and `b` is the x in K's speech
  bubble, so the audience sees the remembered name move into the speech,
  while the cloud keeps it.
- **Draw order.** Manim draws things in the order they were added to the
  scene, so whatever is added last is on top. The surprise is *when* each
  animation adds its mobject:
  - a `Transform`'s mobject is added as `play` starts;
  - a `FadeIn`'s mobject is added a moment later, when the animation begins.

  So `play(FadeIn(bubble), TransformFromCopy(..., words))` puts the bubble
  *on top of* its own words. The fix is `mob.set_z_index(1)`: a higher z-index
  is drawn later, whatever the order of adding.

### Exercise 6

**Goal.** Scene `Ex6`:

1. start with `kx = heard(Bird("K", ...), x)` already on screen;
2. you tell it "y";
3. in one `play`:
   - its speech bubble fades in;
   - a copy of the remembered x moves from the cloud into the bubble;
   - K speaks;
4. caption: "K(x) forgets y, and says x."

**Hints.**

- Build the answer with `ans = say(kx.bird, name_of(x, 1.0), at=...)`. Then
  `ans[0]` is the bubble's shape and `ans[1]` the name.
- Fade in only `ans[0]`, and let the transform bring `ans[1]`.
- Try it first *without* the z-index line. The bubble ends up empty, and this
  is the bug you'll most often meet in Manim. To see what is on top, print
  `[type(m).__name__ for m in self.mobjects]` after the `play`: the last one
  listed is drawn last.

**Check.** At the end, K's bubble holds x, and the cloud still holds x.

<details><summary>Solution</summary>

```python
# lab.py
class Ex6(Scene):
    def construct(self):
        x, y = Bird("x", ANY_COL), Bird("y", ANY2_COL)
        kx = heard(Bird("K", K_COL, height=2.4).move_to([-3.5, -1.2, 0]), x)
        k = kx.bird
        self.add(kx)
        tell(self, None, k, name_of(y), at=[1.0, 1.2, 0])
        ans = say(k, name_of(x, 1.0), at=k.head.get_center() + [3.4, -0.3, 0])
        ans[1].set_z_index(1)  # keep the name above the bubble
        self.play(
            FadeIn(ans[0]),
            TransformFromCopy(kx.cards[0], ans[1]),  # the x on its mind is what it says
            k.speak(times=2),
            run_time=1.2,
        )
        self.play(FadeIn(caption("K(x) forgets y, and says x.")))
```
</details>

Lessons 5 and 6 together are the talk's `Kestrel` scene
(`scenes/p1_forest.py`). Read it now and notice the order: first the rule,
then the hands-up question "You call x to K. What does K answer?", with the
options "x", "nothing yet" and "the name of some bird". The rule lets them
reason it out. The answer is the third: K replies with the name of "K
thinking of x", and that bird comes in.

---

## Lesson 7: answers go back to whoever asked

The Mockingbird is where the old pictures were most confusing. M(x) = x(x)
says: M, told x, calls x's name **to x**. The same bird is the listener *and*
the name said. With bubbles, the two roles are separate on screen: the bubble
*contains* x's name and *flies to* x.

And then? x answers, and its answer goes back to the one who asked, M. M
passes it on to you. Asking another bird and passing on its answer is all
that the Lark does in Lesson 9, so introduce it here.

What does x answer? We don't know which bird x is, so we don't know. Draw
that honestly: a mystery bird, `Bird("?", X_COL)`. It is still a bird, so it
still travels as a portrait, like every other name.

### Exercise 7a: M(x) = x(x)

**Goal.** Scene `Ex7a`:

1. M on the left; x on the right, facing M;
2. you tell M "x";
3. M tells x "x";
4. x answers M with a mystery bird;
5. M replies to you with that mystery bird.

**Hint.** Steps 2 to 4 are three `tell`s; step 5 is a `reply`.

**Check.** From the picture alone: who asked whom, and whose answer did M
pass on?

<details><summary>Solution</summary>

```python
# lab.py
class Ex7a(Scene):
    def construct(self):
        m = Bird("M", M_COL, height=2.4).move_to([-4.2, -0.8, 0])
        x = Bird("x", ANY_COL, height=2.2).move_to([3.4, -0.8, 0]).turn_around()
        mystery = Bird("?", X_COL)  # x's answer: some bird
        self.add(m, x)
        tell(self, None, m, name_of(x), at=[-1.4, 1.6, 0])          # you tell M: "x"
        tell(self, m, x, name_of(x), at=[-0.4, 1.1, 0])             # M tells x: "x"
        tell(self, x, m, name_of(mystery, 0.9), at=[-0.4, 1.1, 0])  # x answers M
        reply(self, m, name_of(mystery, 0.9), at=[-2.2, 1.6, 0])    # M passes it on to you
```
</details>

### Exercise 7b: M(K) = K(K)

**Goal.** As 7a, with K instead of x. This time we *do* know K's answer:
told K, K answers with the name of "K thinking of K" (Lesson 5). M passes
that name on to you. Caption: "M passes on K's answer: the name of K
thinking of K."

**Hint.** `heard(k.copy(), k)` builds "K thinking of K" without touching the
K on screen. The cloud holds a *portrait* of K, not K itself.

<details><summary>Solution</summary>

```python
# lab.py
class Ex7(Scene):
    def construct(self):
        m = Bird("M", M_COL, height=2.4).move_to([-4.2, -0.8, 0])
        k = Bird("K", K_COL, height=2.2).move_to([3.4, -0.8, 0]).turn_around()
        self.add(m, k)
        tell(self, None, m, name_of(k), at=[-1.4, 1.6, 0])     # you tell M: "K"
        tell(self, m, k, name_of(k), at=[-0.4, 1.1, 0])        # M tells K: "K"
        kk = heard(k.copy(), k)                                # the bird K names: K thinking of K
        tell(self, k, m, name_of(kk, 1.3), at=[-0.4, 1.2, 0])  # K answers M
        reply(self, m, name_of(kk, 1.3), at=[-2.2, 1.6, 0])    # M passes it on to you
        self.play(FadeIn(caption("M passes on K’s answer: the name of K thinking of K.")))
```
</details>

---

## Lesson 8: M(M) is two Mockingbirds talking

M(M): a Mockingbird hears "M", so it calls "M" **to a Mockingbird**. That
Mockingbird hears "M", so it calls "M" to a Mockingbird... Drawn with one
bird, this looks like a bird talking to itself, which is not what the rule
says. Drawn with two, they call the name back and forth for ever, and no
answer ever comes back. That is also the picture of the endless loop.

This is where "many birds of each kind" is needed and stays unspoken. On
stage, say "it calls 'M' to a Mockingbird", put up a second one, and move on.

**Ideas.**

- Swapping in Python: `speaker, listener = listener, speaker`.
- A loop that speeds up is a list of times. `tell` already divides its
  times by `speed`, and one `tell` takes `TELL_TIME` seconds at speed 1, so
  `speed=TELL_TIME / t` makes a call take `t` seconds.
- Start slow. The first call is the one the audience must follow; only the
  later ones may blur. At the fastest calls Manim warns that a blink is
  shorter than one frame, and stretches it to one frame: harmless.
- **A loop slide must end exactly where it starts.** Two calls (a to b, then
  b to a) bring the picture back to its start.

### Exercise 8

**Goal.** Scene `Ex8`:

1. two Mockingbirds face each other, and you tell the left one "M";
2. they tell each other "M", back and forth, six times, the first at full
   length and each one faster.

**Stretch.** Add a counter of the calls (`ValueTracker` and `counter(...)`
from `birds/ui.py`), as the talk's `MockingLoop` does.

**Check.** No bird ever talks to itself. Each bubble holds a Mockingbird's
portrait and flies to the *other* Mockingbird.

<details><summary>Solution</summary>

```python
# lab.py
class Ex8(Scene):
    def construct(self):
        a = Bird("M", M_COL, height=2.4).move_to([-3.6, -0.6, 0])
        b = Bird("M", M_COL, height=2.4).move_to([3.6, -0.6, 0]).turn_around()
        self.add(a, b)
        tell(self, None, a, name_of(a), at=[0.0, 2.2, 0])  # you tell a Mockingbird: "M"
        speaker, listener = a, b
        for t in [3.3, 2.4, 1.6, 1.0, 0.6, 0.4]:  # seconds per call
            tell(self, speaker, listener, name_of(speaker), at=[0, 1.6, 0], speed=TELL_TIME / t)
            speaker, listener = listener, speaker
```
</details>

---

## Lesson 9: the Lark, and a bird fond of X

### Why a Lark

The first version drew the fixed-point bird as a dashed box: M "copies"
whatever comes in and "hands the copy" to X, along arrows. That is a machine,
not a forest: nothing in the forest is ever copied or handed over. A second
idea, a bird with a little forest inside it, keeps the birds but asks the
audience to accept a bird with a world inside it.

What works is **a particular bird that has X in mind, and asks X about what a
Mockingbird would answer.** Smullyan already has that bird, the **Lark**:

> L(x)(y) = x(y(y))

In words:

1. Tell a Lark X. Like the Kestrel, it answers with the name of a bird: "a
   Lark thinking of X". That bird comes in.
2. Tell that bird y. It tells X "y(y)": the bird y answers when told y. It
   does **not** ask y.
3. X answers it, and it passes X's answer on to you.

### Describe, don't work out

Why doesn't it ask y? Every bird in the talk follows one rule: **a bird asks
only the bird whose answer it passes on; anything else, it describes.** The
Mockingbird passes on x's answer, so it asks x. The Lark passes on X's
answer, so it asks X, and it *describes* the bird it tells X about.

The fixed point depends on this. The second version of the story had the
Lark do the Mockingbird's job first: call y's name to y, wait for the answer,
and only then ask X. With y the Lark itself, that wait never ends. The second
Lark calls a third, the third calls a fourth, like M(M). The story papered
over it with "that one answers some bird; don't follow it", which is exactly
the step that can never happen.

Programmers know the rule as **call by name** (lazy evaluation): an argument
is passed unevaluated, as a description, and is worked out only if someone
needs it. D(D) = X(D(D)) holds as long as D(D) is never worked out first.
Under **call by value**, working out D(D) is the first thing that happens,
and it never finishes. That is why the Y combinator loops in a strict
language, which needs a variant of it instead.

For an A-level audience: "the winner of next year's World Cup" is a perfectly
good way to talk about a team nobody can name yet. A description is a name.
It is also how Gödel's sentence talks about itself: it doesn't contain
itself, it contains a description that happens to describe it.

On screen, a description is drawn in the talk's notation x(y), with
portraits: `desc(f, a)` draws [f]([a]), "the bird f answers when told a".

### Why a gold bird, not s

An earlier version of the story said: "that bird answers something; call it
s. X answers X(s). So s = X(s)." The audience lost it at "call it s": they
had to hold a letter in their heads, then do algebra with it, while watching
birds.

So the bird nobody can name is **drawn**: a gold bird with no letter
(`Bird("", BOX_COL)`). The audience can point at it.

### The story, in birds

Tell a Lark thinking of X its own name:

1. It will answer some bird. Whichever bird that is, paint it gold. So the
   gold bird *is* "what this Lark answers when told its own name", and a
   legend at the top says so: gold = [Lark]([Lark]).
2. By its rule, it tells X "what I answer when told my own name". That is the
   gold bird, by description. It never works out which bird that is. It
   couldn't: asking itself would be M(M) again. And it doesn't need to.
3. X answers some bird, a mystery bird, and the Lark passes it on to you as
   its answer.
4. But its answer to its own name is the gold bird: that is what we painted
   gold. So the mystery bird is the gold bird.
5. So X, told the gold bird, answers the gold bird. **X is fond of it.**

There is no second Lark and nothing to take on trust: every step is one of
the forest's rules.

**Ideas.**

- The only new code is `desc`; the rest is `tell`, `reply`, `say`, `heard`
  and `comes_in`. The work is the layout, so plan every position first. This
  one keeps every bubble clear of the cloud and of the legend:
  - the Lark on the left, at (-5, -0.3), facing right;
  - X at the top right, at (4.6, 1.3), facing left;
  - the strip along the top free for the rule, then the legend.
- The Lark's name is `name_of(d)`, where `d = heard(lark, x)`: a tiny Lark
  with a tiny cloud. Lesson 5's nested name is what makes "tell it its own
  name" and [Lark]([Lark]) drawable. Draw them at height 1.0 or more, or the
  Lark is lost inside its own portrait.
- "Same bird" is a `Transform`: the mystery bird in the reply turns into the
  gold bird.
- In the practice copy, add the Lark's colour to `birds/theme.py`:
  `L_COL = "#9BC53D"`.

### Exercise 9a: descriptions, and the Lark's rule

**Goal.** In `talking.py`, write `desc(f, a, height=0.7)`, which returns
[f]([a]): two portraits `height` tall and two brackets, side by side. Then
write scene `Ex9a`, L(X)(y) = X(y(y)):

1. the rule at the top, X at the top right, a Lark on the left;
2. you tell the Lark X; it replies with the name of a Lark thinking of X;
   that bird comes in and the plain Lark leaves;
3. y appears; you tell the new bird y;
4. it tells X [y]([y]) (it never asks y);
5. X answers it with a mystery bird; it replies to you with it;
6. caption: "A bird asks only the bird whose answer it passes on."

**Hints.**

- Brackets that match a portrait `height` tall: `T("(", size=round(64 * height))`.
- Bubble centres that work: you to the Lark (-2.6, 2.0) and its reply
  (-2.0, 1.7); you to the new bird (0, 1.5); it to X (0.3, 0.1); X to it
  (2.0, 1.7); the final reply (-1.2, 0).

**Check.** y never hears anything. Every answer flies back to the bird that
asked, and every bubble holds a bird or a description made of birds.

<details><summary>Solution</summary>

```python
# talking.py
def desc(f, a, height=0.7):
    """A description, drawn: "f(a)", the bird f answers when told a, with
    portraits of f and a. A bird can say it without working out which bird
    it is."""
    size = round(64 * height)
    parts = VGroup(name_of(f, height), T("(", size=size), name_of(a, height), T(")", size=size))
    return parts.arrange(RIGHT, buff=0.08)
```

```python
# lab.py
class Ex9a(Scene):
    def construct(self):
        rule = F("L(X)(y) = X(y(y))", {"L": L_COL, "X": X_COL}, size=52).to_edge(UP, buff=0.4)
        x = Bird("X", X_COL, height=1.8).move_to([4.6, 1.3, 0]).turn_around()
        lark = Bird("L", L_COL, height=2.0).move_to([-5.0, -0.3, 0])
        self.play(Write(rule), GrowFromCenter(x), GrowFromCenter(lark))
        # 1. you tell a Lark X: it replies with the name of "a Lark thinking of X"
        tell(self, None, lark, name_of(x), at=[-2.6, 2.0, 0])
        d = heard(Bird("L", L_COL, height=2.0).move_to([-5.0, -0.3, 0]), x)
        said = reply(self, lark, name_of(d, 1.3), at=[-2.0, 1.7, 0])
        comes_in(self, said, d, old=lark)  # that bird comes in; the plain Lark leaves
        lark = d.bird
        # 2. tell it y: it tells X "what y answers when told y", and never asks y
        y = Bird("y", ANY2_COL, height=1.5).move_to([0.2, -2.0, 0]).turn_around()
        x_says = Bird("?", X_COL)  # X's answer: some bird
        self.play(GrowFromCenter(y))
        tell(self, None, lark, name_of(y), at=[0.0, 1.5, 0])
        tell(self, lark, x, desc(y, y, 0.8), at=[0.3, 0.1, 0])
        # 3. X answers it, and it passes X's answer on to you
        tell(self, x, lark, name_of(x_says, 0.9), at=[2.0, 1.7, 0])
        reply(self, lark, name_of(x_says, 0.9), at=[-1.2, 0.0, 0])
        self.play(FadeIn(caption("A bird asks only the bird whose answer it passes on.")))
```
</details>

### Exercise 9b: it hears its own name

**Goal.** Scene `Ex9`, the fixed point as birds talking. Start with a Lark
thinking of X (`heard(lark, x)`) and X on screen, then play the story above:

1. you tell it its own name;
2. the legend appears along the top: the gold bird = [Lark]([Lark]);
3. it tells X [Lark]([Lark]), while a box flashes round the legend's
   description;
4. X answers it with a mystery bird; it replies to you with it;
5. a box flashes round the legend; the mystery bird in the reply turns gold;
6. the Lark and its reply go; you tell X the gold bird, and X replies with
   the gold bird;
7. caption: "X, told the gold bird, answers the gold bird: X is fond of it."

**Hints.**

- The legend:
  `VGroup(name_of(gold, 0.8), T("=", size=48), desc(d, d, 1.0)).arrange(RIGHT, buff=0.2).to_edge(UP, buff=0.3)`.
- Bubble centres: your bubble with the Lark's name (0, 1.3); its bubble to X
  (0.5, 0.1); X to it (2.0, 1.7), clear of the legend; its reply (-1.2, 0);
  you to X (1.4, 1.4); X's reply (1.6, -0.4).
- Step 5 is `Transform(out, say(lark, name_of(gold, 0.9), at=...))`, where
  `out` is the reply from step 4.

**Check.** Watch it with the sound off, as an A-level student would. Can you
tell at every moment who is talking to whom, and what is said? Is there any
moment when a bird waits for an answer nobody gives?

<details><summary>Solution</summary>

```python
# lab.py
class Ex9(Scene):
    def construct(self):
        x = Bird("X", X_COL, height=1.8).move_to([4.6, 1.3, 0]).turn_around()
        d = heard(Bird("L", L_COL, height=2.0).move_to([-5.0, -0.3, 0]), x)
        lark = d.bird
        gold = Bird("", BOX_COL)    # the answer nobody can name: drawn, not lettered
        mystery = Bird("?", X_COL)  # X's answer, before we know which bird it is
        self.add(d, x)
        # 1. tell it its own name
        tell(self, None, lark, name_of(d, 1.3), at=[0.0, 1.3, 0])
        # 2. whatever it answers, paint it gold: gold = (Lark)((Lark))
        legend = VGroup(name_of(gold, 0.8), T("=", size=48), desc(d, d, 1.0)).arrange(RIGHT, buff=0.2)
        legend.to_edge(UP, buff=0.3)
        self.play(FadeIn(legend, shift=0.2 * DOWN))
        # 3. by its rule it tells X "what I answer when told my own name": the gold bird, described
        tell(self, lark, x, desc(d, d, 1.0), at=[0.5, 0.1, 0], also=[flash_box(legend[2])])
        # 4. X answers some bird; it passes that on to you
        tell(self, x, lark, name_of(mystery, 0.9), at=[2.0, 1.7, 0])
        out = reply(self, lark, name_of(mystery, 0.9), at=[-1.2, 0.0, 0])
        # 5. but its answer to its own name is the gold bird
        self.play(Transform(out, say(lark, name_of(gold, 0.9), at=[-1.2, 0.0, 0])), flash_box(legend))
        # 6. so X, told the gold bird, answers the gold bird
        self.play(FadeOut(VGroup(d, out)))
        tell(self, None, x, name_of(gold, 0.9), at=[1.4, 1.4, 0])
        reply(self, x, name_of(gold, 0.9), at=[1.6, -0.4, 0])
        self.play(FadeIn(caption("X, told the gold bird, answers the gold bird: X is fond of it.", size=30)))
```
</details>

### Exercise 9c (challenge): one story, any X

Part 4 tells the same story three times, with X = NOT, the Contrary bird C,
and U ("... can't be proved"). The last time, the answer is not gold: Gödel
named it, so it is a bird labelled G, and the caption says "call it G"
instead of "paint it gold". Turn Exercise 9b into a function:

```python
def d_hears_d(scene, x, answer=None, speed=1.0, notes=()):
    ...
```

`x` is X, already on screen. `answer` is the bird nobody can name (gold if
`None`). `notes` are up to eight clicks, one before each step (Lesson 3b);
`None` in the list plays that step on. It plays the whole story and returns
what it leaves on screen, so the scene can fade it out.

**Hints.**

- `x.label` and `x.bird_color` give X's letter and colour: for the captions,
  and for X's mystery bird, `Bird("?", x.bird_color)`.
- Divide every `run_time` by `speed`, and pass `speed` on to every `tell`.
- Start the story with you telling a Lark X (Exercise 9a, step 2), so that
  the Lark thinking of X is built on screen rather than just appearing.
- Try it with `Bird("NOT", NOT_COL)`: the letter is wider; does anything
  move?
- After the story, a picture formula sums it up: the gold bird, "=",
  "NOT(", the gold bird, ")". Write `fond_eq(x, answer=None)` for it.

**Solution.** `d_hears_d`, `lark_thinking_of` and `fond_eq` in the talk's
`birds/talking.py`. `d_hears_d` also takes `d` (a Lark thinking of X already
on screen) and `clear` (what to fade out as the story starts).

---

## Where it all is in the talk

| Lesson | In the talk |
|---|---|
| 1, 3, 4, 5, 9 | `birds/talking.py`: `name_of`, `say`, `tell`, `reply`, `cloud_shape`, `thought`, `heard`, `comes_in`, `desc`, and the timing knobs `PACE` and `TELL_*` |
| 3b | `birds/base.py`: `SLOW`, `later`, `flush`, the `play` override; `birds/talking.py`: `STEP_BY_STEP`, `click`, `note=` and `also=` |
| 2 | `birds/bird.py`: `facing`, `turn_around`, `beak_tip`, `speak` |
| 3 | `Forest`, the rule (`scenes/p1_forest.py`): you tell x "y", and x replies with a mystery bird |
| 5, 6 | `Kestrel` (`scenes/p1_forest.py`): rule first, then the question, then "K thinking of x" comes in and is told y |
| 7 | `Mockingbird` (`scenes/p2_mockingbird.py`) |
| 8 | `MockingLoop` (`scenes/p2_mockingbird.py`); `mini_mm` in `scenes/p4_three_birds.py`, the small "M(M) again" icon |
| 9 | `SageBird` (`scenes/p3_fixed_points.py`): X, the Lark's rule shown on y (9a), then `d_hears_d` with a click at every step (9b), and `fond_eq`. `LiarBird`, `HaltingBird`, `GodelBird` (`scenes/p4_three_birds.py`): `d_hears_d` at `REPLAY_SPEED` with four clicks each (`replay_notes`), and `answer=Bird("G", G_COL)` for Gödel |

The field guide's third entry is the Lark, L(x)(y) = x(y(y)). The ending says
"Or ban birds that talk about themselves": no Mockingbird, no Lark.

To change any of it: edit, then `make one S=<Scene>` and `make stills`, and
look at the sheet in `stills/`. The last frame of each slide is what the
audience stares at while you talk. For the moments in between, play the
slide.

**Ideas to try** (no solutions):

- The bubble positions in `d_hears_d` are fixed numbers. Make them follow the
  birds (`LARK_SPOT`, `X_SPOT`), so that moving a bird moves its
  bubbles.
- Show the audience why the Lark must describe: a 20-second aside in which
  the Lark *does* work it out, calling its own name to another Lark, which
  calls a third, and so on, never reaching X. It is M(M) again, and it makes
  "describe, don't work out" land.
- Rehearse with `STEP_BY_STEP = False` and `PACE = 1.5`: does any part play
  better on its own?

---

## Appendix: pitfalls and cheat sheet

**Pitfalls met while writing this**

| Symptom | Cause | Fix |
|---|---|---|
| A bubble shows up empty | The bubble was added after its contents, so it covers them (Lesson 6) | `content.set_z_index(1)` |
| A two-step animation jumps straight to the end | `.animate` inside `Succession` computes every target at the start | `Transform(mob, precomputed_copy)` |
| `beak_tip()` points behind a bird after it turned | `Transform` copied the points but not `facing` | Set `bird.facing` by hand after the animation |
| A left-facing beak opens upwards | Rotation sign assumes facing right | Multiply the angle by `self.facing` |
| A turned bird's letter is mirrored | `flip` mirrors the letter too | Flip the letter back |
| Tiny birds look blotchy | Outlines kept full width when scaled | `scale(..., scale_stroke=True)` |
| A tiny bubble looks clumsy | Corner radius and tail width are fixed sizes | Draw it full size, then scale the whole picture (`mini_mm`) |
| A bird on screen jumps into another picture | `heard(bird)` puts `bird` into the new group | Pass a new `Bird` or `bird.copy()` |
| The paused frame shows no bubble: it flew before the stop | `next_slide` calls `wait`, which is a `play`; a kept flight played there | Let a lone `Wait` through without flushing (Lesson 3b) |
| Two captions show at once while one replaces the other | `FadeOut` and `FadeIn` in one `play` cross-fade | Fade the old one in the first half (`rate_func=lambda t: min(1, 2 * t)`), the new one in the second |
| Your bubble's tail crosses birds and captions | A tail down to the screen edge is long | A short tail to a "you" tag (`say(None, ...)`) |
| The audience can't follow a conversation | Any fixed pace is wrong for a live talk | A click per step (`note=`); `SLOW` for everything else |
| `command not found: systemd-run --user ...` | zsh doesn't word-split `$C` | Use a shell function (`cap`) |

**Helpers** (in the talk's `birds/talking.py`)

| Call | Gives |
|---|---|
| `name_of(bird, h)` | the bird's name: a portrait `h` tall |
| `say(speaker, content, at)` | a speech bubble; `speaker=None` is you |
| `tell(scene, speaker, listener, content, at, speed, note, also)` | plays: appear, hold, fly to the listener, blink; `note`: a click first |
| `reply(scene, speaker, content, at, speed, note, also)` | an answer to you, left on screen; returns the bubble |
| `click(scene, note)` | a click before the next animation |
| `desc(f, a, h)` | a description: [f]([a]), the bird f answers when told a |
| `cloud_shape(c, w, h, puffs, r)` | a bumpy outline |
| `thought(content, tip)` | a thought cloud, like `bubble` |
| `heard(bird, *names, side=)` | "bird thinking of names": the bird plus its cloud; `.bird`, `.think`, `.cards` |
| `comes_in(scene, said, new, old)` | the bird named in `said` comes in; `old` leaves |
| `STEP_BY_STEP`, `PACE`, `TELL_APPEAR`, `TELL_HOLD`, `TELL_FLY`, `TELL_BLINK`, `TELL_TIME` | clicks, and the timing of every conversation |
| `SLOW` (`birds/base.py`) | stretches every animation in the talk |
| `x_bird(label, colour)` | X of the fixed-point story, in its place |
| `gold_bird()` | the bird nobody can name |
| `lark_thinking_of(scene, x, speed, notes)` | you tell a Lark X; "a Lark thinking of X" comes in |
| `d_hears_d(scene, x, d, answer, speed, notes, clear)` | the whole fixed-point story |
| `fond_eq(x, answer)` | the picture formula: gold bird = X(gold bird) |
| `bird.turn_around()`, `bird.facing`, `bird.beak_tip()` | facing either way (`birds/bird.py`) |

**Manim calls used here**

`GrowFromPoint`, `GrowFromCenter`, `FadeIn(shift=)`,
`FadeOut(target_position=, scale=)`, `TransformFromCopy`, `Transform`,
`ReplacementTransform`, `Succession`, `Union`, `set_z_index`, `flip(UP)`,
`next_to`, `arrange`, `wait`, `prepare_animation`, `next_slide`,
`NumberPlane`, and `-n a,b` on the command line.
