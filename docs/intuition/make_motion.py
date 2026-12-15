"""Repeated causal queries with independent binary answer flips.

Install Pillow with `python -m pip install Pillow`, then run
`python make_motion.py` to write motion.gif beside this file.
"""

from math import comb, cos, hypot, isclose, tau
from functools import lru_cache
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

W, H, S = 840, 420, 2
NAVY, TEXT, MUTED = "#0B192B", "#FFF6E7", "#B6CBDC"
TEAL, GOLD, CORAL = "#4FE0CC", "#FFCA65", "#FF826F"
TRACK, LINE = "#1A324A", "#365169"


@lru_cache(maxsize=None)
def font(size, face):
    first, second = {
        "r": ("segoeui.ttf", "DejaVuSans.ttf"),
        "b": ("segoeuib.ttf", "DejaVuSans-Bold.ttf"),
        "m": ("consola.ttf", "DejaVuSansMono.ttf"),
    }[face]
    try:
        return ImageFont.truetype(first, size * S)
    except OSError:
        return ImageFont.truetype(second, size * S)


def label(draw, x, y, value, size=18, color=TEXT, face="r", anchor="lm"):
    draw.text((x*S, y*S), str(value), font=font(size, face), anchor=anchor, fill=color)


def box(draw, x0, y0, x1, y1, color, radius=0):
    draw.rounded_rectangle((x0*S, y0*S, x1*S, y1*S), radius=radius*S, fill=color)


def line(draw, x0, y0, x1, y1, color=LINE, width=1):
    draw.line((x0*S, y0*S, x1*S, y1*S), fill=color, width=round(width*S))


COUNT = 96
SERIES = [(1, CORAL), (5, GOLD), (21, TEAL)]


def majority_error(m, p):
    """Binomial upper tail, exact for independent flips with a common p."""
    assert m % 2 == 1
    return sum(comb(m, j)*p**j*(1-p)**(m-j) for j in range(m//2+1, m+1))


assert all(majority_error(m, 0.5) == 0.5 for m, _ in SERIES)
assert isclose(majority_error(5, 0.2), 0.05792)
assert majority_error(21, 0.2) < majority_error(5, 0.2) < 0.2


def arrow(d, a, b, color):
    x, y = a
    u, v = b
    length = hypot(u-x, v-y)
    dx, dy = (u-x)/length, (v-y)/length
    end = (u-23*dx, v-23*dy)
    ex, ey = u-35*dx, v-35*dy
    line(d, x+23*dx, y+23*dy, ex, ey, color, 2.5)
    d.polygon([(end[0]*S, end[1]*S), ((ex-5*dy)*S, (ey+5*dx)*S),
               ((ex+5*dy)*S, (ey-5*dx)*S)], fill=color)


def node(d, point, name, color):
    x, y = point
    d.ellipse(((x-21)*S, (y-21)*S, (x+21)*S, (y+21)*S), outline=color,
              fill=TRACK, width=2*S)
    label(d, x, y-1, name, 19, color, "b", "mm")


def graph(d, y, hidden):
    x_node, y_node = (67, y), (218, y)
    arrow(d, x_node, y_node, MUTED)
    node(d, x_node, "X", TEXT)
    node(d, y_node, "Y", TEXT)
    if hidden:
        u = (143, y-71)
        arrow(d, u, x_node, CORAL)
        arrow(d, u, y_node, CORAL)
        node(d, u, "U", CORAL)
    answer = "No valid adjustment" if hidden else "Adjust for nothing"
    label(d, 143, y+46, answer, 18, CORAL if hidden else TEAL, "b", "mm")


def frame(i):
    im = Image.new("RGB", (W*S, H*S), NAVY)
    d = ImageDraw.Draw(im)
    p = 0.25*(1-cos(tau*i/COUNT + tau/4))
    label(d, 32, 34, "When does asking again help?", 27, TEXT, "b")
    label(d, 807, 35, f"Reply error   {p:.1%}", 22, GOLD, "b", "rm")
    line(d, 268, 74, 268, 394)
    label(d, 143, 82, "Direct effect only", 17, MUTED, "r", "mm")
    graph(d, 126, False)
    line(d, 34, 202, 249, 202)
    label(d, 143, 228, "Hidden common cause", 17, MUTED, "r", "mm")
    graph(d, 339, True)

    label(d, 294, 80, "Probability of a wrong majority", 18, MUTED)
    def x_at(t):
        return 349 + 884*t

    def y_at(q):
        return 277 - 338*q

    for j in range(6):
        x, y = x_at(j/10), y_at(j/10)
        line(d, x_at(0), y, x_at(0.5), y)
        line(d, x, y_at(0), x, y_at(0.5), TRACK)
        label(d, 335, y, f"{j*10}%", 16, MUTED, "r", "rm")
        label(d, x, 296, f"{j*10}%", 16, MUTED, "r", "mm")

    for m, color in SERIES:
        curve = [(x_at(j/400)*S, y_at(majority_error(m, j/400))*S)
                 for j in range(201)]
        d.line(curve, fill=color, width=3*S, joint="curve")

    cx = x_at(p)
    line(d, cx, y_at(0), cx, y_at(0.5), TEXT, 1.5)
    label(d, 570, 322, "Error per independent reply", 17, MUTED, "r", "mm")
    for j, (m, color) in enumerate(SERIES):
        error = majority_error(m, p)
        cy = y_at(error)
        d.ellipse(((cx-6)*S, (cy-6)*S, (cx+6)*S, (cy+6)*S),
                  fill=color, outline=NAVY, width=2*S)
        lx = 378+171*j
        name = "1 reply" if m == 1 else f"{m} replies"
        label(d, lx, 355, name, 17, color, "b", "mm")
        output = "<0.01%" if 0 < error < 0.0001 else f"{error:.2%}"
        label(d, lx, 384, output, 23, color, "m", "mm")
    return im.resize((W, H), Image.Resampling.LANCZOS)


def main():
    frames = [frame(i) for i in range(COUNT)]
    # One shared palette keeps type and grid colors stable throughout the loop.
    sample = Image.new("RGB", (W, H*4))
    for j in range(4):
        sample.paste(frames[j*COUNT//8], (0, H*j))
    palette = sample.quantize(192, dither=Image.Dither.NONE)
    images = [f.quantize(palette=palette, dither=Image.Dither.NONE) for f in frames]
    images[0].save(Path(__file__).with_name("motion.gif"), save_all=True,
                   append_images=images[1:], duration=80, loop=0, disposal=1)


if __name__ == "__main__":
    main()
