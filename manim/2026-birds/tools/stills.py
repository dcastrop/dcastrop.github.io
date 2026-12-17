"""Contact sheets: the last frame of every slide, one PNG per scene.

    python tools/stills.py <slides-folder> <out-folder> Scene1 Scene2 ...

The last frame is what the audience sees while you talk, so check these
after every render (`make preview stills`).
"""

import json
import sys
from pathlib import Path

import av
from PIL import Image, ImageDraw


def last_frame(path):
    frame = None
    with av.open(str(path)) as c:
        for frame in c.decode(video=0):
            pass
    return frame.to_image()


def sheet(folder, scene, out, cols=3, thumb_w=480):
    data = json.loads((folder / f"{scene}.json").read_text())
    shots = []
    for i, s in enumerate(data["slides"], 1):
        img = last_frame(s["file"])  # paths in the JSON are relative to the project
        h = round(img.height * thumb_w / img.width)
        img = img.resize((thumb_w, h))
        d = ImageDraw.Draw(img)
        tag = f"{scene} {i}" + (" (loop)" if s["loop"] else "") + (" (auto)" if s["auto_next"] else "")
        d.rectangle([0, 0, 9 * len(tag) + 10, 22], fill="#000000")
        d.text((5, 4), tag, fill="#FFFF00")
        shots.append(img)
    w, h = shots[0].size
    rows = (len(shots) + cols - 1) // cols
    canvas = Image.new("RGB", (cols * w + (cols + 1) * 6, rows * h + (rows + 1) * 6), "#808080")
    for k, img in enumerate(shots):
        canvas.paste(img, (6 + (k % cols) * (w + 6), 6 + (k // cols) * (h + 6)))
    out.mkdir(parents=True, exist_ok=True)
    canvas.save(out / f"{scene}.png")
    print(out / f"{scene}.png", len(shots), "slides")


if __name__ == "__main__":
    folder, out, *scenes = sys.argv[1:]
    for sc in scenes:
        if (Path(folder) / f"{sc}.json").exists():
            sheet(Path(folder), sc, Path(out))
