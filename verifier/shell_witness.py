"""Pack the integer witnesses for Esgk.ShellBalance from the shell certificate.

Check the packed tables and every ordered signed shell cost using exact integers.
"""

import argparse
import json
from fractions import Fraction
from itertools import product
from math import isqrt
from pathlib import Path

B = 100_000_000
UNIT = 10**15
NORMALIZER = 32_400
_HERE = Path(__file__).resolve().parent
_NAME = "shell-bound-refined.json"
_PLACES = (_HERE.parent / "data/certificates", _HERE.parent / "certificate", _HERE)
CERTIFICATE = next((p / _NAME for p in _PLACES if (p / _NAME).exists()), _PLACES[0] / _NAME)


def _check(condition, *where):
    if not condition:
        raise ValueError(where)


def parameters(data):
    """Validate the geometry and integer moment parameters used to build rows."""
    m = data["m"]
    for key, expected in (("N", 180), ("scale", B)):
        _check(type(data[key]) is int and data[key] == expected, key)
    _check(type(m) is int and m > 0, "cell count")

    inner = None
    if "s" in data:
        _check(type(data["s"]) in (str, int), "exact inner radius")
        inner = Fraction(data["s"]) * 90
    if "grid" in data:
        grid = data["grid"]
    else:
        _check(m == 9 and inner == 62, "missing explicit grid")
        grid = [62, *range(66, 91, 3)]
    _check(
        isinstance(grid, list)
        and len(grid) == m + 1
        and all(type(x) is int for x in grid)
        and 0 < grid[0] < grid[-1] == 90
        and all(a < b for a, b in zip(grid, grid[1:])),
        "grid edges",
    )
    _check(inner is None or grid[0] == inner, "grid inner edge")

    _check(all(type(data[key]) is int for key in ("T", "M")), "integer moments")
    h = _vector(data["H"], m, "H")
    v = _vector(data["V"], m, "V")
    _check(all(x <= 0 for x in h), "nonpositive radial coefficients")
    _check(all(B + 3 * x > 0 for x in v), "positive cell denominators")
    _check(type(data["q"]) in (str, int), "exact deficit coefficient")
    scaled_q = Fraction(data["q"]) * NORMALIZER
    _check(scaled_q.denominator == 1, "integral scaled deficit coefficient")
    return list(zip(grid, grid[1:])), int(scaled_q)


def _fields(m):
    # Each field starts at bit zero of a separate natural number.
    pairs = 2 * m * m
    return ((m, 52), (m, 52), (m, 8), (m, 8), (m, 32), (pairs, 8), (pairs, 32), (4, 32))


def _vector(values, count, *where):
    _check(
        isinstance(values, list)
        and len(values) == count
        and all(type(x) is int for x in values),
        "integer vector",
        *where,
    )
    return values


def _pack(values, count, bits):
    _check(len(values) == count, "field length", len(values), count)
    word = 0
    for x in reversed(values):
        _check(type(x) is int and 0 <= x < 1 << bits, "field overflow", x, bits)
        word = (word << bits) | x
    return word


def _tables(data, m):
    _check(len(data["W"]) == len(data["A"]) == m * (m + 1) // 2, "triangular tables")
    w, f = [None] * (m * m), [None] * (m * m)
    pairs = ((j, k) for j in range(m) for k in range(j, m))
    for (j, k), weight, flow in zip(pairs, data["W"], data["A"], strict=True):
        _vector(weight, 180, "W", j, k)
        _vector(flow, 180, "A", j, k)
        _check(weight == sorted(weight, reverse=True), "weight order", j, k)
        _check(j != k or not any(flow), "diagonal adjustment", j)
        w[m * j + k] = w[m * k + j] = weight
        f[m * j + k] = [B + x for x in flow]
        f[m * k + j] = [B - x for x in flow]
    y = _vector(data["Y"], 101, "Y")
    _check(y == sorted(y), "offset potentials")
    return w, f, y


def weights(data):
    """Return the packed symmetric weights, biased directed adjustments and Y."""
    cells, _ = parameters(data)
    w, f, y = _tables(data, len(cells))
    return (
        [_pack(t, 180, 32) for t in w],
        [_pack(t, 180, 32) for t in f],
        _pack(y, 101, 32),
    )


def _cosines(center, arm, leaf):
    if arm[0] == 0:
        return -UNIT, UNIT
    lo = min(
        (a * a + r * r - leaf[1] ** 2) * UNIT // (2 * a * r)
        for a, r in product(center, arm)
    )
    hi = max(
        -((leaf[0] ** 2 - a * a - r * r) * UNIT // (2 * a * r))
        for a, r in product(center, arm)
    )
    # The minimum can occur at a stationary point along a box edge.
    for side, other in ((center, arm), (arm, center)):
        for x in side:
            c = x * x - leaf[1] ** 2
            if other[0] ** 2 <= c <= other[1] ** 2:
                lo = min(lo, isqrt(c * UNIT**2) // x)
    return max(-UNIT, lo), min(UNIT, hi)


def _offsets(center, arm, leaf):
    if arm[0] == 0:
        return 100, 0
    up, dn = 0, 100
    for a, r, b in product(center, arm, leaf):
        up = max(up, min(100, 50 * abs(a * a - b * b) // (90 * r)))
        heron = ((a + b) ** 2 - r * r) * (r * r - (a - b) ** 2)
        dn = min(dn, isqrt(max(0, 2500 * heron)) // (90 * r))
    return up, dn


def _last_bin(u, v, radius, cap, same):
    """Largest possible chord bin. An exact grid cut belongs to its upper bin."""
    q = 2 * radius**2

    def below(cut):
        if cap < cut or 2 * radius < cut:
            return True
        if not same and u[0] + v[0] <= 0 <= u[1] + v[1]:
            return False
        for x, y in product(u, v):
            z = q * x * y - (q - cut * cut) * UNIT**2
            p = q * q * (UNIT**2 - x * x) * (UNIT**2 - y * y)
            if same:
                if z <= 0 and z * z >= p:
                    return False
            elif z <= 0 or z * z <= p:
                return False
        return True

    low, high = 0, 180
    while low + 1 < high:
        mid = (low + high) // 2
        if below(mid):
            high = mid
        else:
            low = mid
    return low


def _budget(data, cell, scaled_q, j, i, d):
    h, v = data["H"][j], data["V"][j]
    cr = (d - 6) * data["M"] + (3 - d) * h
    ca = d * h
    fixed = NORMALIZER * (
        d * (data["T"] + 2 * data["M"] - h) + data["Y"][100] * d * (3 - d)
    )
    fixed += v * (scaled_q * d - NORMALIZER * (3 - d))
    fixed += 4 * (cr * (i + (cr >= 0)) ** 2 + ca * cell[ca >= 0] ** 2)
    return (NORMALIZER * B * (1 + d) - fixed) // NORMALIZER


def _possible(center, i, leaf):
    return (
        i <= center[1] + leaf[1]
        and center[0] <= leaf[1] + i + 1
        and leaf[0] <= center[1] + i + 1
    )


def rows(data):
    """Yield (center bin, arm bin, eight packed Row fields) in lexical order."""
    cells, scaled_q = parameters(data)
    m = len(cells)
    packing = _fields(m)
    w, f, y = _tables(data, m)
    for j, center in enumerate(cells):
        for i in range(180):
            arm = (i, i + 1)
            lo, hi, up, dn, cost = ([0] * m for _ in range(5))
            idx, base = ([0] * (2 * m * m) for _ in range(2))
            bounds = {}
            for k, leaf in enumerate(cells):
                if not _possible(center, i, leaf):
                    continue
                u, v = bounds[k] = _cosines(center, arm, leaf)
                _check(-UNIT <= u <= v <= UNIT, "cosine range", j, i, k)
                lo[k], hi[k] = u + UNIT, v + UNIT
                up[k], dn[k] = _offsets(center, arm, leaf)
                cost[k] = w[m * j + k][i] + f[m * j + k][i] + y[up[k]] - y[dn[k]]
            for k, l, same in product(bounds, bounds, (False, True)):
                pos = 2 * (m * k + l) + same
                cap = cells[k][1] + cells[l][1]
                idx[pos] = _last_bin(bounds[k], bounds[l], i + 1, cap, same)
                base[pos] = w[m * k + l][idx[pos]]
            budget = [_budget(data, center, scaled_q, j, i, d) for d in range(4)]
            fields = (lo, hi, up, dn, cost, idx, base, budget)
            yield (
                j,
                i,
                tuple(
                    _pack(xs, n, bits)
                    for xs, (n, bits) in zip(fields, packing, strict=True)
                ),
            )


def _unpack(word, count, bits):
    _check(0 <= word < 1 << (count * bits), "packed overflow", count, bits)
    mask = (1 << bits) - 1
    return [(word >> (i * bits)) & mask for i in range(count)]


def _corner_budget(data, cell, scaled_q, j, i, d):
    # Evaluate the original moment without precombining the two coefficients.
    def fixed(a, r):
        return (
            data["T"] * d * NORMALIZER
            + data["M"] * (2 * d * NORMALIZER - (6 - d) * 4 * r * r)
            + data["H"][j] * ((3 - d) * 4 * r * r - d * (NORMALIZER - 4 * a * a))
            + data["V"][j] * (scaled_q * d - (3 - d) * NORMALIZER)
            + data["Y"][-1] * d * (3 - d) * NORMALIZER
        )

    worst = max(fixed(a, r) for a, r in product(cell, (i, i + 1)))
    return B * (1 + d) + (-worst // NORMALIZER)


def _ordered_costs(allowed, arm, base):
    # Reflect the whole shell to fix the first leaf's side. All other signs
    # are independent, including when two leaves use the same radial bin.
    m = len(arm)
    yield 0, 0
    for k in allowed:
        yield 1, arm[k]
        for l, same_kl in product(allowed, (False, True)):
            cost = arm[k] + arm[l] - base[2 * (m * k + l) + same_kl]
            yield 2, cost
            for t, same_kt in product(allowed, (False, True)):
                yield (
                    3,
                    (
                        cost
                        + arm[t]
                        - base[2 * (m * k + t) + same_kt]
                        - base[2 * (m * l + t) + (same_kl == same_kt)]
                    ),
                )


def self_check(data):
    """Unpack every field, verify its indexing and test all signed shell costs."""
    cells, scaled_q = parameters(data)
    m = len(cells)
    packing = _fields(m)
    packed_w, packed_f, packed_y = weights(data)
    w = [_unpack(x, 180, 32) for x in packed_w]
    f = [_unpack(x, 180, 32) for x in packed_f]
    y = _unpack(packed_y, 101, 32)
    _check(y == data["Y"], "Y round trip")
    for j, k in product(range(m), repeat=2):
        a, b = sorted((j, k))
        triangular = m * a - a * (a + 1) // 2 + b
        _check(w[m * j + k] == data["W"][triangular], "W round trip", j, k)
        sign = 1 if j <= k else -1
        _check(
            f[m * j + k] == [B + sign * x for x in data["A"][triangular]],
            "F round trip",
            j,
            k,
        )

    counts = [0] * 4
    expected = [0] * 4
    for row_id, (j, i, packed) in enumerate(rows(data)):
        _check((j, i) == divmod(row_id, 180), "row order", row_id)
        lo, hi, up, dn, arm, idx, base, budget = (
            _unpack(x, n, bits) for x, (n, bits) in zip(packed, packing, strict=True)
        )
        allowed = []
        center = cells[j]
        for k, leaf in enumerate(cells):
            # The possible arm lengths fill the interval from separation to sum.
            separation = max(0, center[0] - leaf[1], leaf[0] - center[1])
            if i + 1 < separation or center[1] + leaf[1] < i:
                _check(
                    lo[k] == hi[k] == up[k] == dn[k] == arm[k] == 0,
                    "leaf padding",
                    j,
                    i,
                    k,
                )
                continue
            allowed.append(k)
            _check(
                (lo[k] - UNIT, hi[k] - UNIT)
                == _cosines(center, (i, i + 1), leaf),
                "cosine round trip",
                j,
                i,
                k,
            )
            _check(
                (up[k], dn[k]) == _offsets(center, (i, i + 1), leaf),
                "offset round trip",
                j,
                i,
                k,
            )
            _check(
                arm[k] == w[m * j + k][i] + f[m * j + k][i] + y[up[k]] - y[dn[k]],
                "arm cost",
                j,
                i,
                k,
            )
        for pos, (cut, value) in enumerate(zip(idx, base, strict=True)):
            k, l = divmod(pos // 2, m)
            if k in allowed and l in allowed:
                _check(cut < 180 and value == w[m * k + l][cut], "base cost", j, i, pos)
                _check(
                    cut == idx[2 * (m * l + k) + pos % 2], "chord symmetry", j, i, pos
                )
            else:
                _check(cut == value == 0, "pair padding", j, i, pos)
        for d in range(4):
            _check(budget[d] == _corner_budget(data, center, scaled_q, j, i, d), "budget", j, i, d)
        for d, factor in enumerate((1, 1, 2, 4)):
            expected[d] += factor * len(allowed) ** d
        for d, cost in _ordered_costs(allowed, arm, base):
            counts[d] += 1
            _check(cost <= budget[d], "local inequality", j, i, d, cost, budget[d])
    _check(counts[0] == m * 180 and counts == expected, "ordered shell counts", counts)
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=CERTIFICATE)
    args = parser.parse_args()
    totals = self_check(json.loads(args.certificate.read_bytes()))
    print(
        f"Checked {totals[0]} packed rows and {sum(totals)} ordered shell costs. Counts by degree {totals}."
    )


if __name__ == "__main__":
    main()
