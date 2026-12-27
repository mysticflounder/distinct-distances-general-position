"""fig_match: the bisector of {a,b} is the line through its two apexes u, v."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402

import figstyle as fs  # noqa: E402

fs.setup()

fig, ax = plt.subplots(figsize=(3.9, 2.75))
u, v = np.array([-0.75, 0.18]), np.array([0.62, 0.46])
d = (v - u) / np.linalg.norm(v - u)
nrm = np.array([-d[1], d[0]])
m = u + 0.66 * (v - u)
a, b = m + 0.52 * nrm, m - 0.52 * nrm
o = np.array([-0.22, -0.36])
f = u + np.dot(o - u, d) * d
ax.plot(*zip(u - 0.2 * d, v + 0.2 * d), color=fs.CONSTR, lw=0.8)
for p in (u, v):
    for w in (a, b):
        ax.plot(*zip(p, w), color=fs.BLUE, lw=0.8)
ax.plot(*zip(a, b), color=fs.INK, lw=1.4)
ax.plot(*zip(o, f), color=fs.ORANGE, lw=1.5)
assert abs(np.linalg.norm(u - a) - np.linalg.norm(u - b)) < 1e-12
fs.points(ax, [u, v, a, b], s=16)
ax.plot(*o, marker="x", color=fs.INK, ms=4, mew=0.8)
for p, s, off in ((u, "u", (-0.03, 0.08)), (v, "v", (0.03, 0.08)), (a, "a", (0.0, 0.08)), (b, "b", (0.05, -0.07)), (o, "o", (-0.02, -0.09))):
    ax.text(*(p + off), f"${s}$", ha="center", va="center")
ax.text(*(o + 0.22 * (f - o) + (-0.04, 0.0)), r"$h(a,b)=\ell(u,v)$", color=fs.ORANGE, ha="right", va="center", fontsize=8,
        bbox=dict(fc="white", ec="none", pad=0.6))
fs.geometry_axes(ax)
fs.save(fig, "fig_match")
