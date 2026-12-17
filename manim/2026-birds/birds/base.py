"""The base class every scene uses.

How a scene becomes slides (manim-slides):
  - `self.beat(notes)` starts a new slide: the presentation stops there until
    you click. Its `notes` are the speaker notes for the slide that starts.
  - `self.loop(notes)` starts a slide that repeats until you click (use it for
    "waiting" animations: a pulse, a counter). Its animations must end where
    they started, or the loop jumps.
  - `self.end_scene()` fades everything out and moves straight on to the next
    scene, so changing scene costs one click, not two.
  - `self.later(f, hold)` keeps `f` (something that plays animations) until
    the next animation, and plays it first. If no click came in between, it
    waits `hold` seconds first. `tell` uses it: a bubble stays on screen until
    whatever comes next, so if the next step waits for a click, the bubble is
    there while you talk, and your click sends it flying.

EDIT: SLOW stretches every animation in the talk (1 = the run_time written in
the scenes, 2 = twice as long). Speaker notes are terse reminders, shown in
the presenter window (`make present`) and in the web version's speaker view
(press S).
"""

import os
from pathlib import Path

from manim import FadeOut, MovingCameraScene, Wait, config
from manim.animation.animation import prepare_animation
from manim_slides import Slide

SLOW = 1.5  # EDIT


class BirdSlide(Slide):
    skip_reversing = True  # no reversed videos: faster renders, smaller web export

    def __init__(self, *args, **kwargs):
        folder = Path(os.environ.get("BIRDS_SLIDES", "slides"))
        super().__init__(*args, output_folder=folder, **kwargs)
        # hold each slide's final state for a few frames, so the frame shown
        # while paused is clean (no half-faded leftovers)
        self.wait_time_between_slides = 0.1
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

    def beat(self, notes=""):
        self.next_slide(notes=notes)

    def loop(self, notes=""):
        self.next_slide(loop=True, notes=notes)

    def clear_all(self, run_time=0.6):
        mobs = [m for m in self.mobjects]
        if mobs:
            self.play(*[FadeOut(m) for m in mobs], run_time=run_time)

    def end_scene(self, run_time=0.6):
        self.next_slide(auto_next=True)
        self.clear_all(run_time)


class BirdCameraSlide(BirdSlide, MovingCameraScene):
    """For scenes that zoom (the calculator)."""
