# How Talking Birds Broke Mathematics: build, present, publish.
#
#   make preview         all scenes at 480p15 (fast; for checking)
#   make stills          contact sheets of every slide's last frame (stills/)
#   make live            all scenes at 1080p60, for the talk itself
#   make present         present the 1080p60 version (needs `make live`)
#                        FOLDER=slides-web: the 720p version (after `make web`)
#                        FOLDER=slides-preview: the 480p version (after `make preview`)
#   make web             720p30 web version in web/ (published by the site)
#   make serve           the web version at http://localhost:8000/ (Ctrl-C to stop)
#   make one S=Kestrel   re-render one scene (Q=-qh for 1080p60, default -ql)
#
# Every render runs under a memory cap (CAP), so the machine never swaps.
# EDIT: VENV if your environment lives elsewhere; THEME=light for a light background.

VENV  ?= $(HOME)/.venvs/manim-birds
MS     = $(VENV)/bin/manim-slides
PY     = $(VENV)/bin/python
CAP   ?= 3G
CAPPED = systemd-run --user --scope -q -p MemoryMax=$(CAP) -p MemorySwapMax=0
THEME ?= dark
Q     ?= -ql
FOLDER ?= slides

# The talk, in order: file:Scene
TALK = p0_hook.py:Title p0_hook.py:Hook \
       p1_forest.py:Forest p1_forest.py:Kestrel \
       p2_mockingbird.py:Mockingbird p2_mockingbird.py:MockingLoop p2_mockingbird.py:PythonCrash \
       p3_fixed_points.py:CosCalculator p3_fixed_points.py:NoFixedPoint p3_fixed_points.py:SageBird \
       p4_three_birds.py:LiarBird p4_three_birds.py:HaltingBird p4_three_birds.py:GodelBird \
       p5_ending.py:Ending
SCENES = $(foreach s,$(TALK),$(lastword $(subst :, ,$(s))))

# $(1) = quality flag, $(2) = slides folder, $(3) = entries of TALK to render
define render
	@for s in $(3); do f=$${s%%:*}; c=$${s##*:}; echo "== $$c"; \
	  BIRDS_THEME=$(THEME) BIRDS_SLIDES=$(2) $(CAPPED) $(MS) render $(1) scenes/$$f $$c \
	    2>&1 | grep -v -E 'SyntaxWarning|re\.match|elif re\.' | grep -E 'Error|error|Traceback|File "|Rendered|^\s+\w+Error' ; \
	  test -f $(2)/$$c.json || { echo "FAILED: $$c"; exit 1; }; done
endef

.PHONY: preview live web web-render present serve one stills clean

preview:
	$(call render,-ql,slides-preview,$(TALK))

live:
	$(call render,-qh,slides,$(TALK))

web-render:
	$(call render,-qm,slides-web,$(TALK))

# The site serves web/ as https://dcastrop.github.io/manim/2026-birds/web/
web: web-render
	rm -rf web
	$(CAPPED) $(MS) convert --folder slides-web --offline \
	  -cprogress=true -ccontrols=true -cslide_number=true -chash=true \
	  $(SCENES) web/index.html
	@du -sh web

present:
	$(MS) present --folder $(FOLDER) $(SCENES)

serve:
	python3 -m http.server --bind 127.0.0.1 --directory web 8000

one:
	@test -n "$(S)" || { echo "usage: make one S=SceneName [Q=-qh]"; exit 1; }
	$(call render,$(Q),$(if $(filter -qh,$(Q)),slides,$(if $(filter -qm,$(Q)),slides-web,slides-preview)),$(filter %:$(S),$(TALK)))

stills:
	$(PY) tools/stills.py slides-preview stills $(SCENES)

clean:
	rm -rf media slides-preview stills
