"""fig_rings: the annulus and its eleven rings, to scale."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402

import figstyle as fs  # noqa: E402

fs.setup()

fig = plt.figure(figsize=(fs.FULL_WIDTH, 2.8))
ax = fig.add_axes([0.0, 0.0, 0.46, 1.0])
g = [x / 90 for x in fs.GRID]
for i, (lo, hi) in enumerate(zip(g, g[1:])):
    fs.draw_annulus(ax, inner=lo, outer=hi, fill=fs.RING_FILL if i % 2 else "#EEF2F6", lw=0.3)
rng = np.random.default_rng(7)
rad = np.sqrt(rng.uniform(4 / 9, 1, 46))
th = rng.uniform(0, 2 * np.pi, 46)
fs.points(ax, np.c_[rad * np.cos(th), rad * np.sin(th)], s=6)
ax.plot([0], [0], marker="x", color=fs.INK, ms=4, mew=0.8)
ax.text(0, -0.07, r"centroid $o$", ha="center", va="top", fontsize=8)
arrow = dict(arrowstyle="-|>", mutation_scale=7, color=fs.INK, lw=0.7, shrinkA=0, shrinkB=0)
for ang, r, lab, f in ((38, 1.0, r"$\rho$", 0.42), (150, 2 / 3, r"$\frac23\rho$", 0.40)):
    w = np.array([np.cos(np.radians(ang)), np.sin(np.radians(ang))])
    ax.annotate("", xy=r * w, xytext=(0, 0), arrowprops=arrow, zorder=7)
    ax.text(*(f * w + (0, 0.10)), lab, ha="center", va="center")
fs.geometry_axes(ax)
ax.set_xlim(-1.04, 1.04)
ax.set_ylim(-1.04, 1.04)
fs.panel_label(ax, "(a)", x=0.02)
ax = fig.add_axes([0.52, 0.30, 0.46, 0.36])
for i, (lo, hi) in enumerate(zip(fs.GRID, fs.GRID[1:])):
    ax.axvspan(lo, hi, color=fs.RING_FILL if i % 2 else "#EEF2F6", lw=0)
    ax.text((lo + hi) / 2, 0.5, f"${i}$", ha="center", va="center", fontsize=8 if i < 10 else 5.5)
for e in fs.GRID:
    ax.axvline(e, color=fs.RING_EDGE, lw=0.5)
ax.set_xlim(60, 90)
ax.set_ylim(0, 1)
ax.set_yticks([])
ax.set_xticks(fs.GRID)
ax.set_xticklabels([f"${e}$" for e in fs.GRID], fontsize=7)
ax.get_xticklabels()[-2].set_ha("right")
ax.get_xticklabels()[-1].set_ha("left")
ax.set_xlabel(r"distance from $o$, in units of $\rho/90$")
ax.set_title(r"ring numbers $j$", fontsize=8)
fig.text(0.50, 0.96, "(b)", va="top", fontsize=9)
fs.save(fig, "fig_rings")
