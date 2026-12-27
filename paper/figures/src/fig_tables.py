"""fig_tables: the certificate tables W and y."""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402

import figstyle as fs  # noqa: E402

fs.setup()

ROOT = os.path.dirname(os.path.dirname(fs.FIGDIR))
# the certificate is in data/certificates/ or in certificate/
CAND = [os.path.join(os.path.dirname(ROOT), "data", "certificates"),
        os.path.join(ROOT, "data", "certificates"), os.path.join(ROOT, "certificate")]
CERT = next(p for p in (os.path.join(c, "shell-bound-refined.json") for c in CAND) if os.path.exists(p))
C = json.load(open(CERT))
pairs = [(j, k) for j in range(11) for k in range(j, 11)]
W = {p: np.array(w) / 1e8 for p, w in zip(pairs, C["W"])}
fig, axs = plt.subplots(1, 2, figsize=(fs.FULL_WIDTH, 2.5), gridspec_kw=dict(width_ratios=[1.6, 1], wspace=0.28))
ax = axs[0]
x = np.arange(181)
for w in W.values():
    ax.stairs(w, x, color=fs.LIGHT, lw=0.35)
for p, c, s in (((0, 0), fs.GREEN, "$j=k=0$"), ((5, 5), fs.BLUE, "$j=k=5$"), ((10, 10), fs.ORANGE, "$j=k=10$")):
    ax.stairs(W[p], x, color=c, lw=1.3, label=s)
ax.set_xlim(0, 180)
ax.set_ylim(0, None)
ax.set_xlabel(r"length $t$, in units of $\rho/90$")
ax.set_ylabel(r"$W_{jk}(t)$")
ax.legend(loc="upper right")
ax = axs[1]
ax.stairs(np.array(C["Y"]) / 1e8, np.arange(102) * 0.9, color=fs.INK, lw=1.2)
ax.set_xlim(0, 90)
ax.set_ylim(0, None)
ax.set_xlabel(r"offset, in units of $\rho/90$")
ax.set_ylabel(r"$y$")
for ax, s in zip(axs, ("(a)", "(b)")):
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    fs.panel_label(ax, s, x=-0.02, y=1.12)
fs.save(fig, "fig_tables")
