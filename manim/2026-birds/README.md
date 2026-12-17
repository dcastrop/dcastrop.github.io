# How Talking Birds Broke Mathematics

A 30-minute talk for A-level students, presented by talking over Manim
animations (manim-slides). Web version, unlisted:
<https://dcastrop.github.io/manim/2026-birds/web/>

## Layout

| Path | What it is |
|---|---|
| `scenes/p0_hook.py` … `p5_ending.py` | one file per part of the talk; each class is a scene |
| `birds/theme.py` | colours, fonts, sizes, dark/light theme |
| `birds/bird.py` | the drawing of a bird (all birds share it) |
| `birds/ui.py` | text, the speech-bubble shape, field guide, cards, icons |
| `birds/talking.py` | who says what to whom: `tell`, `say`, thought clouds (`heard`), and the Lark's D(D) story shared by Parts 3 and 4 (`d_hears_d`) |
| `TUTORIAL.md` | how the talking pictures work, with exercises |
| `Makefile` | build, present, publish; the talk's scene order (`TALK`) |
| `tools/stills.py` | contact sheets: the paused frame of every slide |
| `web/` | the published web version (the only output committed) |

Ignored by git and by Jekyll: `media/` (Manim's cache), `slides*/` (rendered
slides), `stills/`.

## Setup (once)

    sudo apt install build-essential python3-dev pkg-config libcairo2-dev libpango1.0-dev
    uv venv --python 3.12 ~/.venvs/manim-birds
    uv pip install --python ~/.venvs/manim-birds/bin/python -r requirements.txt

LaTeX is not needed: all text uses Pango (fonts Lato and JetBrains Mono).

## Editing the videos by hand

1. Find the scene. The talk order is `TALK` in the `Makefile`; each scene is a
   class in `scenes/`. Every place meant for hand edits is marked `EDIT`:

       grep -n "EDIT" scenes/*.py birds/*.py

2. Change it. What to change where:
   - **Wording**: the strings in `T(...)`, `F(...)` (formulas; the dict
     says which letters are coloured) and `caption(...)`.
   - **Speed**: `SLOW` in `birds/base.py` stretches every animation in the
     talk (1.5 now; 2 = twice the `run_time=` written in the scenes). The
     conversations also take their timing from `PACE` and `TELL_*` at the
     top of `birds/talking.py`. Pauses cost nothing: the talk stops at every
     `self.beat(...)` until you click.
   - **A click per step**: `note="..."` on `tell(...)`, `reply(...)` or
     `comes_in(...)` puts a click before that step (the bubble before it
     stays on screen while you talk); delete the note to drop the click.
     `STEP_BY_STEP = False` in `birds/talking.py` drops all of them at once.
     Part 4's replays stop where `replay_notes` says.
   - **Clicks**: `self.beat("notes")` starts a new slide (one click).
     Delete a beat to merge two slides; add one to split a slide.
     `self.loop()` starts a slide that repeats until you click (it must end
     as it began). `self.end_scene()` fades out and moves straight on to
     the next scene.
   - **Speaker notes**: the string in `self.beat("- a\n- b")`. They appear in
     the presenter window, and in the web version's speaker view (press S).
   - **Positions and sizes**: `.move_to([x, y, 0])` and `height=`. The screen
     is about 14.2 wide and 8 tall, with (0, 0) in the middle.
   - **Who says what to whom**: `tell(self, speaker, listener, name, at=...)`
     plays one bubble; `at` is where the bubble sits, `speaker=None` is you.
     `reply(...)` is an answer to you, which stays on screen. The picture
     rules are at the top of `birds/talking.py`; keep them, so the audience
     can always tell who is talking to whom. Every answer is a drawn bird,
     never a letter: a mystery bird `Bird("?", ...)` until we know which.
   - **Colours, fonts, text sizes**: `birds/theme.py` only, so the birds keep
     one colour all talk. `make live THEME=light` re-renders on a light
     background.
   - **Order of scenes**: reorder, add or remove entries in `TALK`.

3. Re-render that scene fast and look at it:

       make one S=Kestrel          # 480p, a few seconds to a minute
       make stills                 # stills/Kestrel.png: every paused frame
       ~/.venvs/manim-birds/bin/manim-slides present --folder slides-preview Kestrel

   Watch the whole movement once, not just the stills: the stills show only
   where each slide stops.

## Presenting

    make live        # all scenes at 1080p60 (takes a while)
    make present     # F = full screen, Q = quit

Before `make live`, present a version already rendered with
`make present FOLDER=slides-web` (720p, after `make web`) or
`FOLDER=slides-preview` (480p). To try the web version in a browser:
`make serve`, then open <http://localhost:8000/>.

Next slide: Right arrow or Page Down (clickers send Page Down);
previous: Left or Page Up. With two screens, a presenter window shows the
notes and the next slide. Keys are in `.manim-slides.toml`.

## Publishing the web version

    make web         # renders at 720p30 into web/ (self-contained, no CDN)

Then commit `web/` (and the sources); Actions deploys it. It is not linked from
the site and is kept out of `sitemap.xml` (`_config.yml` defaults). The QR code
on the last slide opens it: if you move it, change `SLIDES_URL` in
`scenes/p5_ending.py` and the target in the `Makefile`.

Re-publish only finished versions: every commit of `web/` adds its videos to
the repository's history.

## Facts to keep right when rewording

- M(M) turns into M(M): the picture never grows (Python overflows only because
  it keeps a note per pending call).
- The liar (the gold bird = NOT(the gold bird)) never settles. Gödel's G does not flip: it is true and
  unprovable, assuming maths never proves false things, and only "from these
  rules".
- The halting proof: no H is right about *every* program. Real tools handle
  many programs (yes / no / don't know).
- Dates: Gödel mentioned incompleteness at Königsberg on 7 September 1930,
  aged 24; Hilbert's "We must know. We will know." was on 8 September 1930.
  Turing's paper: 1936, aged 23.
- cos from 0 in radians: 0.74 at press 11, 0.739085 from press 36; in degrees,
  0.999848 from press 2.
- The Lark is Smullyan's: L(x)(y) = x(y(y)). Told X, a Lark answers with the
  name of "a Lark thinking of X", D = L(X), and D(D) = X(D(D)). On screen D is
  never lettered, and D(D) is the gold bird.
- D(D) = X(D(D)) holds only if D(D) is passed on unevaluated (call by name).
  The talk's rule for it: a bird asks only the bird whose answer it passes on;
  anything else, it describes. So the Lark, told y, tells X "y(y)" and never
  asks y. TUTORIAL.md, Lesson 9, explains why.
- Say "a Mockingbird" (another one), never "infinitely many birds": the
  pictures need a second bird of a kind, and nobody asks.
- Credit Raymond Smullyan, *To Mock a Mockingbird* (1985), for the birds.
