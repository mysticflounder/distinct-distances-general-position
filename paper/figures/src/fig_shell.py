"""fig_shell: a shell of three points, its arms, bases and two offsets."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402

import figstyle as fs  # noqa: E402

fs.setup()

fig, axs = plt.subplots(1, 2, figsize=(fs.FULL_WIDTH, 2.7), gridspec_kw=dict(width_ratios=[1, 1.1]))
o = np.array([0.0, 0.0])
z = np.array([-0.80, 0.0])
r = 0.95
q = [z + r * np.array([np.cos(np.radians(t)), np.sin(np.radians(t))]) for t in (57, 24, -38)]
ax = axs[0]
t = np.radians(np.linspace(-62, 80, 300))
ax.plot(z[0] + r * np.cos(t), z[1] + r * np.sin(t), color=fs.CONSTR, lw=fs.LW_THIN)
ax.plot([z[0], 0.32], [0, 0], color=fs.CONSTR, lw=0.7, ls=(0, (3, 2)))
for p in q:
    ax.plot(*zip(z, p), color=fs.BLUE, lw=1.3)
for i, j in ((0, 1), (0, 2), (1, 2)):
    ax.plot(*zip(q[i], q[j]), color=fs.ORANGE, lw=1.1)
fs.points(ax, [z] + q, s=14)
ax.plot(0, 0, marker="x", color=fs.INK, ms=4, mew=0.8)
for p, s, d in ((z, "z", (-0.07, 0)), (o, "o", (0.05, -0.08)), (q[0], "a", (0.05, 0.06)), (q[1], "b", (0.07, 0.03)), (q[2], "c", (0.07, -0.03))):
    ax.text(*(p + d), f"${s}$", ha="center", va="center")
ax.text(-0.60, 0.42, "arm", color=fs.BLUE, ha="right", fontsize=8)
ax.text(-0.13, 0.12, "base", color=fs.ORANGE, ha="right", fontsize=8)
fs.geometry_axes(ax)
fs.panel_label(ax, "(a)", x=0.0)
# (b) both offsets of one pair
ax = axs[1]
a, b = np.array([-0.78, 0.74]), np.array([0.24, 0.52])
m = (a + b) / 2
d = (b - a) / np.linalg.norm(b - a)
nrm = np.array([-d[1], d[0]])
foot_l = a + np.dot(o - a, d) * d
foot_b = m + np.dot(o - m, nrm) * nrm
ax.plot(*zip(a - 0.25 * d, b + 0.25 * d), color=fs.CONSTR, lw=0.7)
ax.plot(*zip(a, b), color=fs.INK, lw=1.3)
ax.plot(*zip(m + 0.28 * nrm, m - 1.02 * nrm), color=fs.CONSTR, lw=0.7, ls=(0, (4, 2)))
ax.plot(*zip(o, foot_l), color=fs.BLUE, lw=1.3)
ax.plot(*zip(o, foot_b), color=fs.ORANGE, lw=1.3)
fs.points(ax, [a, b], s=14)
ax.plot(0, 0, marker="x", color=fs.INK, ms=4, mew=0.8)
ax.text(*(a + (-0.03, 0.08)), "$a$", ha="center")
ax.text(*(b + (0.04, 0.07)), "$b$", ha="center")
ax.text(0.07, -0.05, "$o$", ha="left", va="center")
ax.text(*((o + foot_l) / 2 + (0.05, 0.0)), r"$\ell(a,b)$", color=fs.BLUE, ha="left", va="center")
ax.text(*((o + foot_b) / 2 + (-0.02, -0.10)), r"$h(a,b)$", color=fs.ORANGE, ha="center", va="center")
ax.text(*(m - 1.0 * nrm + (0.05, 0.0)), "bisector", fontsize=8, color=fs.MUTED, ha="left", va="center")
fs.geometry_axes(ax)
fs.panel_label(ax, "(b)", x=0.0)
fs.save(fig, "fig_shell")
