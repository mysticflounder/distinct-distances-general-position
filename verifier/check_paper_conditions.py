"""Check conditions (C1)-(C5) of the paper, as printed, in exact arithmetic.

Usage: python3 -B check_paper_conditions.py [shell-bound-refined.json]
The candidate numbers come from shell_witness.rows. Every condition of the
finite-check proposition is evaluated here with separate code, and so are the
price-table conditions and the table of ring constants.
"""

import json
import sys
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import shell_witness as sw  # noqa: E402

G = (60, 63, 66, 69, 72, 75, 78, 81, 84, 87, 89, 90)
B, U, QD = 10**8, 10**15, Q(5, 36)


def need(ok, *where):
    if not ok:
        raise ValueError(where)


def moment(c, j, u, t, d):
    """10^8 times M_j(u,t,d), formula (moment) of the paper."""
    t2, u2 = Q(t * t, 8100), Q(u * u, 8100)
    return (c["T"] * d + c["mu"] * ((6 - d) * t2 - 2 * d)
            + c["eta"][j] * (d * (1 - u2) - (3 - d) * t2)
            + c["nu"][j] * (QD * d - (3 - d)))


def c1(j, i, k, lo, hi):
    need(-U <= lo <= hi <= U, "range", j, i, k)
    us, ts = (G[j], G[j + 1]), (i, i + 1)
    if hi != U:
        need(i >= 1, "C1 i", j, i, k)
        for u, t in product(us, ts):
            need((u * u + t * t - G[k] ** 2) * U <= hi * 2 * u * t, "C1+", j, i, k)
    if lo != -U:
        need(i >= 1, "C1 i", j, i, k)
        for r, r0, r1 in ((G[j], i, i + 1), (i, G[j], G[j + 1])):
            for s in (r0, r1):
                need((r * r + s * s - G[k + 1] ** 2) * U >= lo * 2 * r * s, "C1-", j, i, k)
            if r0 * U <= r * lo <= r1 * U:
                need((r * lo) ** 2 <= (r * r - G[k + 1] ** 2) * U * U, "C1v", j, i, k)


def c2(j, i, k, up, dn):
    need(0 <= up <= 100 and 0 <= dn <= 100, "C2 range")
    if up != 100:
        top = max(G[j + 1] ** 2 - G[k] ** 2, G[k + 1] ** 2 - G[j] ** 2)
        need(i >= 1 and 10 * top < 18 * i * (up + 1), "C2+", j, i, k)
    if dn != 0:
        need(i >= 1, "C2 i", j, i, k)
        for u, v, t in product(G[j:j + 2], G[k:k + 2], (i, i + 1)):
            right = 2 * (u * u + v * v) * t * t - t**4 - (u * u - v * v) ** 2
            need(4 * t * t * 81 * dn * dn <= 100 * right, "C2-", j, i, k)


def c3(i, k, l, x, y, s, sign):
    need(0 <= s <= 179, "C3 range")
    if s == 179 or G[k + 1] + G[l + 1] < s + 1 or 2 * (i + 1) < s + 1:
        return
    if sign == -1:
        need(x[0] + y[0] > 0 or x[1] + y[1] < 0, "C3 antipodal", i, k, l)
    n = 2 * (i + 1) ** 2
    for a, b in product(x, y):
        # a*b + sign*sqrt(rad) > U^2 (1 - (s+1)^2/n), cleared by n
        lead = n * a * b - (n - (s + 1) ** 2) * U * U
        rad = n * n * (U * U - a * a) * (U * U - b * b)
        ok = (lead > 0 or lead * lead < rad) if sign == 1 else (lead > 0 and lead * lead > rad)
        need(ok, "C3 corner", i, k, l, s, sign)


def main():
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else sw.CERTIFICATE
    data = json.loads(path.read_bytes())
    need(tuple(data["grid"]) == G, "grid")
    c = {"T": 37962963, "mu": 6413896, "eta": [-h for h in data["H"]], "nu": data["V"]}
    need(data["T"] == c["T"] and data["M"] == -c["mu"], "constants")
    need(min(c["eta"]) >= 0, "eta")
    y = data["Y"]
    need(len(y) == 101 and y[0] >= 0 and all(a <= b for a, b in zip(y, y[1:])), "offset prices")
    W, A = {}, {}
    pairs = [(j, k) for j in range(11) for k in range(j, 11)]
    for (j, k), w, a in zip(pairs, data["W"], data["A"], strict=True):
        need(len(w) == len(a) == 180 and w[-1] >= 0, "lengths")
        need(all(p >= q for p, q in zip(w, w[1:])), "monotone")
        need(j != k or not any(a), "transfer diagonal")
        W[j, k] = W[k, j] = w
        A[j, k], A[k, j] = a, [-v for v in a]
    for j in range(11):
        den = B + 3 * c["nu"][j]
        need(den > 0, "denominator")
        lam = (c["T"] + (1 + QD) * c["nu"][j]) / den
        b = lam - (2 * c["mu"] - c["eta"][j] * (1 - Q(G[j] ** 2, 8100))) / den
        need(lam - Q(41, 108) == Q(1, 27 * B) * Q(B, den) and b < Q(61, 200), "ring", j)
    packing = sw._fields(11)
    seen, prices = 0, 0
    for j, i, packed in sw.rows(data):
        need((j, i) == divmod(seen, 180), "order")
        seen += 1
        lo, hi, up, dn, _, idx, _, _ = (
            sw._unpack(x, n, bits) for x, (n, bits) in zip(packed, packing, strict=True))
        ks = [k for k in range(11) if G[j] <= G[k + 1] + i + 1
              and G[k] <= G[j + 1] + i + 1 and i <= G[j + 1] + G[k + 1]]
        x = {k: (lo[k] - U, hi[k] - U) for k in ks}
        arm, base = {}, {}
        for k in ks:
            c1(j, i, k, *x[k])
            c2(j, i, k, up[k], dn[k])
            arm[k] = W[j, k][i] + A[j, k][i] + y[up[k]] - y[dn[k]]
        for k, l, sign in product(ks, ks, (1, -1)):
            s = idx[2 * (11 * k + l) + (sign == 1)]
            c3(i, k, l, x[k], x[l], s, sign)
            base[k, l, sign] = W[k, l][s]
        # (C4): the largest budgets that it allows, rounded down
        beta = [(B - y[100] * d * (3 - d) - max(
            moment(c, j, u, t, d) for u, t in product(G[j:j + 2], (i, i + 1)))) // 1
            for d in range(4)]
        need(beta[0] >= 0, "C5 empty", j, i)
        for k in ks:
            need(arm[k] <= beta[1], "C5 one", j, i, k)
            for l, s in product(ks, (1, -1)):
                two = arm[k] + arm[l] - base[k, l, s]
                need(two <= beta[2], "C5 two", j, i, k, l)
                left = beta[3] - two
                for m in ks:
                    for r in (1, -1):
                        need(arm[m] - base[k, m, r] - base[l, m, s * r] <= left,
                             "C5 three", j, i, k, l, m)
                        prices += 1
    need(seen == 1980, "rows")
    print(f"(C1)-(C5) hold for all {seen} pairs (j,i); {prices} three-point prices checked.")


if __name__ == "__main__":
    main()
