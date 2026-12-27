"""Independent replay of the three weighted-shell certificates.

Usage: python3 audit_shell_bound.py path/to/certificate.json
Only the integer weights are inputs. Geometry uses units of 1/90.
"""

import json
import sys
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import isqrt
from pathlib import Path


def check(condition, detail):
    if not condition:
        raise ValueError(detail)


B = 100_000_000
LEGACY_M = -6_187_828
REFINED_GRID = [60, 63, 66, 69, 72, 75, 78, 81, 84, 87, 89, 90]
REFINED_SLOPE = Q(41, 108)
REFINED_Q = Q(5, 36)
CELLS = [(a, a + 3) for a in range(63, 90, 3)]
UNIT = 1 << 80


def angles(center, leaf, i):
    """Store x = cos(theta) as x*abs(x), an increasing map with rational extrema."""
    if i == 0:
        return Q(-1), Q(1)
    radii = (i, i + 1)
    values = []
    for a, r, b in product(center, radii, leaf):
        x = Q(a * a + r * r - b * b, 2 * a * r)
        values.append(x * abs(x))
    # At an edge minimum with fixed x and variable t, cos² = t²/x².
    for fixed, varying in ((center, radii), (radii, center)):
        for x in fixed:
            t2 = x * x - leaf[1] ** 2
            if varying[0] ** 2 <= t2 <= varying[1] ** 2:
                values.append(Q(t2, x * x))
    lo, hi = max(Q(-1), min(values)), min(Q(1), max(values))
    check(lo <= hi, (center, leaf, i))
    return lo, hi


def lower_root(x, positive):
    """Integer lower bound on ±UNIT sqrt(x), exact at grid points."""
    num = x.numerator * UNIT**2
    den = x.denominator
    z = isqrt(num // den)
    return z if positive else -z - (z * z * den != num)


def base_bin(u, v, same, rmax, cap):
    # Opposite sides can be antipodal even when no corner is antipodal.
    if not same and u[0] <= -v[0] and u[1] >= -v[1]:
        return min(179, cap, 2 * rmax)
    dot = min(
        lower_root(abs(x * y), x * y >= 0)
        + lower_root((1 - abs(x)) * (1 - abs(y)), same)
        for x, y in product(u, v)
    )
    return min(179, cap, isqrt(2 * rmax * rmax * (UNIT - dot) // UNIT))


def offset(center, leaf, i, y):
    if i == 0:
        return y[100] - y[0]
    # h in units of 1/90 is |a²-b²|/(2i). For l² use the Gram determinant.
    h = max(abs(a * a - b * b) for a, b in product(center, leaf))
    high = min(100, 100 * h // (180 * i))
    low = 100
    for a, b, r in product(center, leaf, (i, i + 1)):
        det = 4 * a * a * r * r - (a * a + r * r - b * b) ** 2
        low = min(low, isqrt(10_000 * max(0, det)) // (180 * r))
    return y[high] - y[low]


def vector(v, n):
    check(len(v) == n and all(type(x) is int for x in v), "integer vector")
    return v


def replay(data):
    refined = data["s"] == "2/3"
    wide = data["s"] == "31/45"
    cells = [(62, 66), *CELLS[1:]] if wide else CELLS
    if refined:
        check(data.get("grid") == REFINED_GRID, "refined grid")
        cells = list(zip(REFINED_GRID, REFINED_GRID[1:]))
    m = len(cells)
    M = -6_413_896 if refined else LEGACY_M
    T = data["T"]
    check(type(T) is int, "integer moment coefficient")
    cutoff = (5 - Q(cells[0][0], 90) ** 2) / 12
    check(T == (37_962_963 if refined else 37_711_935 if wide else 37_542_601), "moment coefficient")
    ratio = REFINED_Q if refined else 3 * cutoff - 1
    check(32_400 % ratio.denominator == 0, "integral deficit scale")
    scaled_ratio = (32_400 * ratio.numerator) // ratio.denominator
    if wide or refined:
        check(data["q"] == str(ratio), "deficit coefficient")
    for name, expected in {
        "scale": B,
        "M": M,
        "N": 180,
        "m": m,
        "n0": 2,
        "s": str(Q(cells[0][0], 90)),
        "cap_slope": str(cutoff),
    }.items():
        check(type(data[name]) is type(expected) and data[name] == expected, name)
    y = vector(data["Y"], 101)
    h, v = (vector(data[k], m) for k in ("H", "V"))
    check(y == sorted(y) and min(y) >= 0, "offsets")
    check(max(h) <= 0, "radial multipliers")
    # The refined proof sums the deficit identity with a signed multiplier.
    # Positivity is needed when isolating D in each cell inequality.
    check(min(B + 3 * x for x in v) > 0, "cell denominators")
    if not refined:
        check(min(v) >= 0, "legacy deficit multipliers")
    w, flow = {}, {}
    pairs = list(combinations_with_replacement(range(m), 2))
    for (j, k), row, f in zip(pairs, data["W"], data["A"], strict=True):
        vector(row, 180)
        vector(f, 180)
        check(row == sorted(row, reverse=True) and min(row) >= 0, (j, k))
        check(j != k or not any(f), "diagonal")
        w[j, k] = w[k, j] = row
        flow[j, k], flow[k, j] = f, [-a for a in f]

    # Diameter control gives the 1/4 annulus loss for the refined grid.
    lines = [(cutoff, Q(1, 4) if refined else Q(1, 3))]
    for (lo, hi), price, deficit in zip(cells, h, v, strict=True):
        loss = min(price * (1 - Q(t * t, 8100)) for t in (lo, hi))
        slope = (T + (1 + ratio) * deficit) / (B + 3 * deficit)
        intercept = slope + (2 * M - loss) / (B + 3 * deficit)
        check(intercept < (Q(61, 200) if refined else Q(1, 3)), "inner line")
        lines.append((slope, intercept))
    slope = min(s for s, _ in lines)
    if refined:
        check(REFINED_SLOPE == cutoff == slope == Q(41, 108), "refined slope")
        check(REFINED_Q == 3 * cutoff - 1, "aligned deficit")
        # 41*n - 108*D is integral. The strict case bound gives < 32.94.
        check(108 * Q(61, 200) < 33 and 32 < 108 * Q(3, 10), "integer rounding")
        check(2 * (3 * cutoff - 1) >= Q(1, 4), "diameter deficit")
        for n in range(65, 73):
            check(REFINED_SLOPE * n - Q(3, 10) >= 3 * n // 8, ("threshold", n))
        check(REFINED_SLOPE * 10_000 - Q(3, 10) >= 3795, "10,000 points")
    else:
        check(slope == (cutoff if wide else Q(T, B)), "common slope")
    print("minimum slope", slope)
    margin = min(608 * (s - Q(3, 8)) - b for s, b in lines)
    check(margin > 0 and min(s for s, _ in lines) >= Q(3, 8) + Q(1, 2350), "608")
    for n in range(601, 608):
        check(slope * n - Q(1, 3) >= 3 * n // 8, n)
    print("margin at 608", margin, "max inner loss", max(b for _, b in lines[1:]))

    if wide:
        check(min(144 * (s - Q(3, 8)) - b for s, b in lines[1:]) > 0, "interior threshold")
        for n in (144, 152):
            check((n - 1) % 3 != 0, "partial shell")
            check(4 * (3 * (3 * n // 8) - n + 1) - Q(111, 100) <= 4 * ratio * n,
                  "exceptional annulus")
        # The threshold is checked below using every affine line and integrality.
        for n in range(137, 161):
            applicable = lines[1:] if n in (144, 152) else lines
            check(min(s * n - b for s, b in applicable) > 3 * n // 8, ("threshold", n))
        print("strict three-eighths check passed for sizes 137 through 160")
    counts = [0] * 4
    worst = [None] * 4
    for j, center in enumerate(cells):
        for i in range(180):
            cosines, arms = {}, {}
            for k, leaf in enumerate(cells):
                if i > center[1] + leaf[1] or i + 1 < max(
                    center[0] - leaf[1], leaf[0] - center[1]
                ):
                    continue
                cosines[k] = angles(center, leaf, i)
                arms[k] = w[j, k][i] + flow[j, k][i] + offset(center, leaf, i, y)
            # Each signed leaf is a separate type. Keep both reflections.
            types = list(product(arms, (-1, 1)))
            bases = {}
            for p, q in combinations_with_replacement(types, 2):
                k, l = p[0], q[0]
                cap = cells[k][1] + cells[l][1]
                b = base_bin(cosines[k], cosines[l], p[1] == q[1], i + 1, cap)
                bases[p, q] = w[k, l][b]
            for d in range(4):
                # Maximize the two independent linear terms by their signs.
                cr = (d - 6) * M + (3 - d) * h[j]
                ca = d * h[j]
                fixed = 32_400 * (d * (T + 2 * M - h[j]) + y[-1] * d * (3 - d))
                fixed += v[j] * (scaled_ratio * d - 32_400 * (3 - d))
                fixed += 4 * (cr * (i + (cr >= 0)) ** 2 + ca * center[ca >= 0] ** 2)
                budget = 32_400 * B - fixed
                for leaves in combinations_with_replacement(types, d):
                    charge = sum(arms[p[0]] for p in leaves)
                    if d >= 2:
                        charge -= bases[leaves[0], leaves[1]]
                    if d == 3:
                        charge -= (
                            bases[leaves[0], leaves[2]] + bases[leaves[1], leaves[2]]
                        )
                    gap = budget - 32_400 * charge
                    if gap < 0:
                        raise ValueError((j, i, leaves, gap))
                    counts[d] += 1
                    if worst[d] is None or gap < worst[d]:
                        worst[d] = gap
    expected = [1980, 36052, 391270, 3029584] if refined else [1620, 24536, 222448, 1445372]
    check(counts == expected, "signed multiset coverage")
    for d in range(4):
        print(
            "size",
            d,
            "signed multisets",
            counts[d],
            "min slack",
            Q(worst[d], 32_400 * B),
        )


if __name__ == "__main__":
    replay(json.loads(Path(sys.argv[1]).read_bytes()))
