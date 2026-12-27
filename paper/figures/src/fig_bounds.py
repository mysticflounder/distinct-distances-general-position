"""fig_bounds: lower bounds for D(P), shown as the excess over n/3."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402

import figstyle as fs  # noqa: E402

fs.setup()

n = np.arange(4, 151)
ours = (41 * n - 32) / 108
ab = n // 3 + 1
ley, iva, bho = 4 * (n - 1) / 11, (13 * n - 12) / 36, 203 * n / 600
assert all(ours > ley) and all(ours > iva) and all((ours > bho) == (n >= 8))
assert all(ours[n >= 28] >= ab[n >= 28] + 1e-9)
fig, ax = plt.subplots(figsize=(fs.FULL_WIDTH, 2.9))
ax.plot(n, ab - n / 3, ls="none", marker=".", ms=2.4, color=fs.MUTED, mec="none")
for y, c, ls, lw, t in (
        (ours, fs.ORANGE, "-", 1.5, r"$(41n-32)/108$, Theorem 1"),
        (ley, fs.BLUE, "-", 0.9, r"$4(n-1)/11$, Leyva"),
        (iva, fs.GREEN, "--", 0.9, r"$(13n-12)/36$, Ivaj1"),
        (bho, fs.INK, ":", 0.9, r"$(1/3+1/200)n$, Bhowmick")):
    ax.plot(n, y - n / 3, color=c, ls=ls, lw=lw)
    dy = {fs.BLUE: 0.12, fs.GREEN: -0.14}.get(c, 0)
    ax.text(152, (y - n / 3)[-1] + dy, t, va="center", fontsize=8, color=fs.INK)
ax.text(152, 0.27, r"$\lfloor n/3\rfloor+1$ (dots)", va="center", fontsize=8, color=fs.INK)
ax.axhline(0, color=fs.LIGHT, lw=0.5, zorder=0)
ax.set_xlim(0, 150)
ax.set_xlabel(r"number of points $n$")
ax.set_ylabel(r"lower bound for $D(P)$, minus $n/3$")
for side in ("top", "right"):
    ax.spines[side].set_visible(False)
fs.save(fig, "fig_bounds")
