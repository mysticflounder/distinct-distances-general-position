"""fig_bounds: lower bounds for D(P), shown as the excess over n/3."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402

import figstyle as fs  # noqa: E402

fs.setup()

n = np.arange(4, 151)
ours = np.ceil((41 * n - 32) / 108)
ab = n // 3 + 1
easy = np.ceil((n - 1) / 3)
assert all(ours[n >= 7] >= ab[n >= 7]) and all(ours[n >= 28] > ab[n >= 28])
fig, ax = plt.subplots(figsize=(fs.FULL_WIDTH, 2.7))
for y, c, m, t in ((easy, fs.MUTED, "s", r"$\lceil (n-1)/3\rceil$, counting"),
                   (ab, fs.BLUE, "D", r"$\lfloor n/3\rfloor+1$, \'Agoston and Bhowmick"),
                   (ours, fs.ORANGE, "o", r"$\lceil (41n-32)/108\rceil$, Theorem 1")):
    ax.plot(n, y - n / 3, ls="none", marker=m, ms=2.2, color=c, mec="none", label=t)
x = np.array([4, 150])
ax.plot(x, (41 * x - 32) / 108 - x / 3, color=fs.ORANGE, lw=0.6)
ax.axhline(0, color=fs.LIGHT, lw=0.5, zorder=0)
ax.set_xlim(0, 152)
ax.set_xlabel(r"number of points $n$")
ax.set_ylabel(r"lower bound for $D(P)$, minus $n/3$")
for side in ("top", "right"):
    ax.spines[side].set_visible(False)
ax.legend(loc="upper left", handlelength=1.0)
fs.save(fig, "fig_bounds")
