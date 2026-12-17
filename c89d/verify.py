"""Rebuild the marking cover and check graph, local and continuous inequalities."""

from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations

import numpy as np

import algebra as t


def run(path):
    c = t.cert
    code, desc = np.fromfile(path, np.int64).reshape(-1, 2).T
    rows = [(code >> (4 * i) & 15).astype(np.int32) for i in range(7)]
    graphs = (code >> 28).astype(np.int32)

    def bit(i, j):
        i, j = sorted([i, j])
        return (j * (j - 1)) // 2 + i

    def link(i, j):
        return graphs >> bit(i, j) & 1

    hits = [[x >> i & 1 for x in rows] for i in range(4)]
    h = [sum(v) for v in hits]
    # Before division by 7*den*24, each size-three ordered choice occurs once.
    values = np.zeros(len(code), dtype=object)
    tab = np.empty(1 << 24, dtype=object)
    for seq in combinations_with_replacement(range(8), 7):
        start = sum(v << (3 * j) for j, v in enumerate(seq))
        for e in range(8):
            tab[start + (e << 21)] = t.score(seq, e & 1, e >> 1 & 1, e >> 2)
    for i, j, k in permutations(range(4), 3):
        masks = np.sort(
            np.array(hits[i]) + 2 * np.array(hits[j]) + 4 * np.array(hits[k]), axis=0
        )
        key = sum(v << (3 * a) for a, v in enumerate(masks))
        key += (link(i, j) + 2 * link(i, k) + 4 * link(j, k)) << 21
        values += tab[key]

    # Generate rooted canonical names independently, trying both colours.
    def name(g, i):
        return min(
            sum(
                ((g >> bit(a, b)) & 1) << bit(u, v)
                for v, b in enumerate(order)
                for u, a in enumerate(order[:v])
            )
            ^ flip
            for p in permutations(set(range(5)) - {i})
            for order in [p + (i,)]
            for flip in [0, 1023]
        )

    names = [name(g, 4) for g in range(1024)]
    kinds = sorted(set(names))
    roots = {g: [name(g, i) for i in range(5)] for g in kinds}
    co = dict(zip([g for g in kinds if min(roots[g]) != g], c["sym5"], strict=True))

    def q(g):
        return co.get(g, Q(0))

    sym = np.array(
        [t.integer(24 * (q(g) - sum(map(q, roots[g])) / 5)) for g in names],
        dtype=object,
    )
    for x in rows:
        values -= sym[graphs + 64 * x]

    # Recompute reports using miss intersections, without hit-set identities.
    def matrix(key, n, d):
        A = np.zeros((n, d, d), dtype=object)
        for k, v in c[key]:
            assert len(v) == d and (k * 10**12).denominator == 1 and 0 <= k * 10**12 < n
            a = np.array([int(y * 10**12) for y in v], dtype=object)
            A[int(k * 10**12)] += np.outer(a, a)
        return A * (14 * t.den // 10**24)

    unit = matrix("two", 128, 24)
    fine = matrix("fine", 6, 40)

    def shared(i, j):
        return sum((1 - u) * (1 - v) for u, v in zip(hits[i], hits[j]))

    for i, j in permutations(range(4), 2):
        w, r = sorted(set(range(4)) - {i, j})

        def links(a):
            return link(i, a) + 2 * link(j, a)

        def basic(a):
            return links(a) + 4 * np.where(h[a] < 2, h[a], np.maximum(2, h[a] - 2))

        values -= unit[16 * h[i] + 2 * h[j] + link(i, j), basic(w), basic(r)]
        pick = (h[i] == 5) & (h[j] == 5)

        def report(a):
            return (links(a) + 4 * (h[a] == 5) * (1 + 3 * shared(i, a) + shared(j, a)))[
                pick
            ]

        values[pick] -= fine[
            (2 * shared(i, j) + link(i, j))[pick], report(w), report(r)
        ]
    assert len(c["joint"]) == 2061
    if c["joint"]:
        # Use sorted incidence rows, independent of the other replay's histograms.
        masks = [v for v in range(128) if v.bit_count() in [0, 1, 2, 7]] + [128]
        prefixes = sorted(
            (a, b, u, e)
            for a in (0, 5, 6)
            for b in (0, 5, 6)
            if a <= b
            for u in range(8)
            if 0 <= u <= 7 - b and 7 - a - b <= u
            for e in [0, 1]
        )
        H = matrix("joint", len(prefixes), 4 * len(masks))

        def pack(col, other, links):
            code = other * 32 + links
            for v in np.sort(col, axis=0):
                code = code * 16 + v
            return code

        sym = []
        v = np.repeat(np.array(masks, dtype=np.int64), 4)
        ln = np.arange(len(v)) % 4
        for a, b, u, e in prefixes:
            # Label the four parts consecutively. The canonical y misses
            # the first 7-a positions, z the common part and its own tail.
            col = [
                int(k < 7 - a)
                + 2 * int(k < u or 7 - a <= k < 14 - a - b - u)
                + 4 * ((v[:, None] >> k) & 1)
                + 8 * ((v[None, :] >> k) & 1)
                for k in range(7)
            ]
            sym.append(
                pack(
                    col,
                    1 * (v[:, None] == 128) + 2 * (v[None, :] == 128),
                    16 * e + 4 * ln[:, None] + ln[None, :],
                )
            )
        keys, ix, cnt = np.unique(
            np.array(sym).ravel(), return_inverse=True, return_counts=True
        )
        assert len(keys) == 34912 and len(prefixes) == 20
        val = np.zeros(len(keys), dtype=object)
        np.add.at(val, ix.ravel(), H.ravel())
        assert not np.any(val % cnt.astype(object))
        val //= cnt.astype(object)
        for i, j in permutations(range(4), 2):
            w, r = sorted(set(range(4)) - {i, j})
            keep = np.where(
                np.isin(h[i], (0, 5, 6)) & np.isin(h[j], (0, 5, 6)) & (h[i] <= h[j])
            )[0]

            def other(t):
                return (h[t][keep] > 0) & (h[t][keep] < 5)

            ln = 16 * link(i, j)[keep] + sum(
                q * link(a, b)[keep]
                for q, a, b in [(4, i, w), (8, j, w), (1, i, r), (2, j, r)]
            )
            col = [
                sum(
                    (1 - hits[t][k][keep]) * q * (~other(t))
                    for t, q in [(i, 1), (j, 2), (w, 4), (r, 8)]
                )
                for k in range(7)
            ]
            code = pack(col, 1 * other(w) + 2 * other(r), ln.astype(np.int64))
            ix = np.searchsorted(keys, code)
            assert np.all(keys[ix] == code)
            values[keep] -= val[ix] * np.where(h[i][keep] == h[j][keep], 1, 2)
    assert len(c["split"]) == 140
    if c["split"]:
        types = sorted(
            (a, b, k, e)
            for a, b in combinations_with_replacement(range(8), 2)
            for k in range(8)
            if k <= 7 - b and k >= 7 - a - b
            for e in (0, 1)
        )
        assert len(types) == 140
        H = matrix("split", 1, len(types))[0]
        keys = np.array([((8 * a + b) * 8 + k) * 2 + e for a, b, k, e in types])

        def flag(i, j):
            return np.searchsorted(
                keys,
                (
                    (8 * np.minimum(h[i], h[j]) + np.maximum(h[i], h[j])) * 8
                    + shared(i, j)
                )
                * 2
                + link(i, j),
            )

        for i in range(1, 4):
            j, k = sorted({1, 2, 3} - {i})
            values -= 4 * H[flag(0, i), flag(j, k)]
    group = desc >> 16
    weight = desc % 65536
    assert len(values) == 489262 and group.max() == 396943
    totals = np.zeros(396944, dtype=object)
    number = np.zeros(396944, dtype=np.int64)
    np.add.at(totals, group, values * weight)
    np.add.at(number, group, weight)
    assert number.sum() == 560511 and min(number) > 0
    best = min(Q(v, int(n) * 7 * t.den * 24) for v, n in zip(totals, number))
    print("direct minimum", best, flush=True)
    assert best == Q(424661131694219687992019, 420000000000000000000000000)
    t.check_cells(best * Q(49, 100))
    t.continuous(best * Q(49, 100))
    return totals, number, best


def main():
    import argparse
    import subprocess
    import tempfile
    from pathlib import Path

    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--inputs", type=Path, help="also verify published inputs using this cache"
    )
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as tmp:

        def build(name):
            exe = Path(tmp) / name
            subprocess.run(
                ["g++", "-std=c++17", "-O3", here / (name + ".cpp"), "-o", exe],
                check=True,
            )
            return exe

        if args.inputs:
            import inputs

            inputs.replay(args.inputs, build("inputs"))
        subprocess.run([build("k4_cover")], cwd=tmp, check=True)
        run(Path(tmp) / "k4_cover.bin")
    print("PASS  finite checks for c7 >= 2231 / 100000000000")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
