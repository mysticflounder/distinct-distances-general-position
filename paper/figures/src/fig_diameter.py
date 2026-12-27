"""fig_diameter: a diameter endpoint x with three diameter neighbours."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402

import figstyle as fs  # noqa: E402

fs.setup()

fig, axs = plt.subplots(1, 2, figsize=(fs.FULL_WIDTH, 2.75))
z = np.array([0.0, 0.0])
u = lambda t: np.array([np.cos(np.radians(t)), np.sin(np.radians(t))])
a, b, c = u(117), u(86), u(64)
assert np.linalg.norm(a - c) < 1
t = np.radians(np.linspace(0, 360, 721))
for k, ax in enumerate(axs):
    if k == 0:
        s = np.radians(np.linspace(48, 134, 200))
        ax.plot(np.cos(s), np.sin(s), color=fs.CONSTR, lw=fs.LW_THIN)
        for q in (a, b, c):
            ax.plot(*zip(z, q), color=fs.BLUE, lw=1.1)
        ax.plot(*zip(a, c), color=fs.CONSTR, lw=0.8, ls=(0, (3, 2)))
        ax.text(*(0.55 * a + (-0.07, 0)), r"$\delta$", ha="center", va="center")
    else:
        # lens: the points at distance at most delta from z, a and c
        g = np.linspace(-1.1, 1.1, 1100)
        X, Y = np.meshgrid(g, np.linspace(-0.15, 1.1, 640))
        ok = np.ones_like(X, bool)
        for q in (z, a, c):
            ok &= (X - q[0]) ** 2 + (Y - q[1]) ** 2 <= 1
        ax.contourf(X, Y, ok.astype(float), levels=[0.5, 1.5], colors=[fs.RING_FILL], zorder=0)
        s = np.radians(np.linspace(236, 304, 200))
        ax.plot(b[0] + np.cos(s), b[1] + np.sin(s), color=fs.ORANGE, lw=1.3)
        ax.plot(*zip(z, b), color=fs.ORANGE, lw=1.1)
        ax.text(b[0] + 0.62, b[1] - 1.02, r"distance $\delta$ from $b$", color=fs.ORANGE,
                ha="center", va="top", fontsize=8)
    fs.points(ax, [z, a, b, c], s=14)
    for q, nme, off in ((z, "x", (0, -0.09)), (a, "a", (-0.06, 0.05)), (b, "b", (0, 0.07)), (c, "c", (0.06, 0.05))):
        ax.text(q[0] + off[0], q[1] + off[1], f"${nme}$", ha="center", va="center")
    fs.geometry_axes(ax)
    ax.set_xlim(-0.95, 0.95)
    ax.set_ylim(-0.2, 1.12)
    fs.panel_label(ax, "(a)" if k == 0 else "(b)", x=0.02)
fs.save(fig, "fig_diameter")
