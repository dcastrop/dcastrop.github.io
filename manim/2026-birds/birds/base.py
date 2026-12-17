"""The base class every scene uses.

How a scene becomes slides (manim-slides):
  - `self.beat(notes)` starts a new slide: the presentation stops there until
    you click. Its `notes` are the speaker notes for the slide that starts.
  - `self.loop(notes)` starts a slide that repeats until you click (use it for
    "waiting" animations: a pulse, a counter). Its animations must end where
    they started, or the loop jumps.
  - `self.end_scene()` fades everything out and moves straight on to the next
    scene, so changing scene costs one click, not two.

EDIT: speaker notes are terse reminders, shown in the presenter window
(`make present`) and in the web version's speaker view (press S).
"""

import os
from pathlib import Path

from manim import FadeOut, MovingCameraScene
from manim_slides import Slide


class BirdSlide(Slide):
    skip_reversing = True  # no reversed videos: faster renders, smaller web export

    def __init__(self, *args, **kwargs):
        folder = Path(os.environ.get("BIRDS_SLIDES", "slides"))
        super().__init__(*args, output_folder=folder, **kwargs)
        # hold each slide's final state for a few frames, so the frame shown
        # while paused is clean (no half-faded leftovers)
        self.wait_time_between_slides = 0.1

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
