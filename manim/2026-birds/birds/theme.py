"""Colours, fonts and sizes shared by every scene.

EDIT: this is the one place to restyle the whole talk.
  - Switch theme without editing: `make live THEME=light` (or BIRDS_THEME=light).
  - Every bird keeps one colour all talk; change it here, not in the scenes.
  - Font sizes: CAPTION is the smallest size meant to be read from the back
    of a hall. Raise it rather than shrinking text in a scene.
"""

import os

from manim import config

THEME = os.environ.get("BIRDS_THEME", "dark")  # EDIT: "dark" or "light"

if THEME == "light":
    BG = "#F4F1EA"
    FG = "#1E1E1E"
    MUTED = "#6B6760"
    FAINT = "#C9C3B6"
    PANEL = "#E7E1D4"
else:
    BG = "#1E1E1E"
    FG = "#ECECEC"
    MUTED = "#9A9A9A"
    FAINT = "#4A4A4A"
    PANEL = "#2B2B2B"

config.background_color = BG

# Bird colours: the same in both themes. Meaning is never carried by colour
# alone (ticks, crosses and words do that), so colour-blind viewers lose nothing.
K_COL = "#F2C14E"     # Kestrel (gold)
M_COL = "#2EC4B6"     # Mockingbird (teal)
ANY_COL = "#A9ADB4"   # "any bird" x
ANY2_COL = "#7E838B"  # "any bird" y
X_COL = "#D8B98F"     # the mystery bird X (sand)
NOT_COL = "#FF7A6B"   # NOT (coral)
H_COL = "#A98BE6"     # H, the halting checker (purple)
CON_COL = "#F78FB3"   # Contrary (pink)
U_COL = "#3D86C6"     # "... can't be proved" (deep blue)
G_COL = "#7CC4F2"     # Gödel's sentence G (light blue)
COS_COL = "#F4A259"   # the cos curve
L_COL = "#9BC53D"     # Lark (green)
BEAK = "#FFA94D"
BEAK_DARK = "#E8892B"
OUTLINE = "#151515"
BOX_COL = "#FFD166"   # highlights, "hands up"

FONT = "Lato"
MONO = "JetBrains Mono"

# Font sizes (Manim units: 48 is Manim's default).
TITLE = 60
HEAD = 46
BODY = 38
CAPTION = 34
SMALL = 28
