"""Exact triple scores, polynomial expansion and simplex polarization."""

import json
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path


def decode(a):
    if type(a) is int:
        return Q(a, 10**12)
    if isinstance(a, list):
        return list(map(decode, a))
    return {k: decode(v) for k, v in a.items()}


from functools import lru_cache
from hashlib import sha256
from math import comb, lcm

raw = Path(__file__).with_name("joint2231.json").read_bytes()
assert (
    sha256(raw).hexdigest()
    == "dec5c9460737a212628ee74b75aa99a942cd56be973f41ff0ecf7108242e3da0"
)
cert = decode(json.loads(raw))
assert "hypothesis" not in cert and not cert["pair"]
assert cert["target"] == Q(2231, 1000) and cert["tilt"] == Q(273248658486, 10**12)
assert len(cert["transition"]) == 14 and all(
    len(row) == 10 for row in cert["transition"]
)
assert len(cert["moment"]) == 2 and len(cert["null"]) == 4
C = cert["target"]
L = Q(9, 4)
lam = cert["tilt"] / C
charge = cert["charge"]
mixed = Q(8280981029, 2500000)
assert int(cert["outsiders"] * 10**12) == 5 and min(charge) >= 0 and len(charge) == 2
assert cert["extensions"] == [[Q(56, 100), 1, 0, Q(3984334688014, 10**12)]]
assert charge == [Q(3013409216036, 10**12), Q(2985647161331, 10**12)]
S = cert["squares"]
den = 10**90 * 2**10 * 3**3 * 7**2


def integer(t):
    v = t * den
    assert v == int(v)
    return int(v)


@cache
def dot(name, i, j):
    return sum((row[i] * row[j] for row in S.get(name, [])), Q(0))


def rooted_type(bits):
    a, b, c, d, e, f = bits
    return min(
        tuple(sorted(zip((a ^ u, b ^ u, c ^ u), (f ^ u, e ^ u, d ^ u)))) for u in (0, 1)
    )


def table():
    edges = list(combinations(range(4), 2))
    vals = {}
    for bits in product((0, 1), repeat=6):
        edgeset = dict(zip(edges, bits))
        keys = [
            rooted_type(
                tuple(edgeset[tuple(sorted([perm[i], perm[j]]))] for i, j in edges)
            )
            for perm in permutations(range(4))
        ]
        vals[rooted_type(bits)] = sorted(keys)
    out = {k: Q(0) for k in vals}
    weights = iter(cert["sym"])
    for k, keys in sorted(vals.items()):
        if k != keys[0]:
            a = next(weights)
            out[k] += a
            out[keys[0]] -= a * keys.count(k) / keys.count(keys[0])
    assert next(weights, None) is None
    assert all(sum(out[k] for k in keys) == 0 for keys in vals.values())
    return out


delta = table()


def index(j, i):
    return 2 * j + i - (j > 0) - (j == 7)


def transition(j, i, a, b):
    return cert["transition"][index(j, i)][[0, 4, 7, 9][a] + b - a]


def quartic(c, x, d, h):
    powers = [
        x**4,
        x**3 * d,
        x**3 * h,
        x * x * d * d,
        x * x * d * h,
        x * x * h * h,
        x * d**3,
        x * d * d * h,
        x * d * h * h,
        x * h**3,
        d**4,
        d**3 * h,
        d * d * h * h,
        d * h**3,
        h**4,
    ]
    assert len(c) == len(powers)
    return sum(a * b for a, b in zip(c, powers))


def check_cells(allowance):
    # Use fourth differences to recover all degree-four simplex coefficients.

    leaves = []
    for j in range(8):
        for i in range(2):
            if not 0 <= j - i <= 6:
                continue

            @cache
            def at(p):
                x = sum(p)
                d = p[i] + p[i + 2]
                e = p[2 * i] + p[2 * i + 1]
                f = quartic(cert["moment"][0], x, d, p[2 - i]) + quartic(
                    cert["moment"][1], x, e, p[1 + i]
                )
                if j == 0:
                    f -= C * quartic(cert["weight"], x, e, p[1])
                if j == i == 1:
                    f -= C * quartic(cert["weight"], x, d, p[1])
                for a in range(4):
                    for b in range(a, 4):
                        f -= transition(j, i, a, b) * p[a] * p[b] * x * x
                return f

            scores = []
            for alpha in counts(4):
                code = [v for v, r in enumerate(alpha) for _ in range(r)]
                score = Q(0)
                for bits in product([0, 1], repeat=4):
                    p = [0] * 4
                    for b, a in zip(bits, code):
                        p[a] += b
                    score += (-1) ** sum(bits) * at(tuple(p))
                scores.append(score / 24 + allowance)
            leaves.append(simplex(scores, 4))
    print("polarization", leaves, flush=True)


@cache
def incident(j, mask, yz, yw, zw):
    i, u, v = [mask >> p & 1 for p in range(3)]
    h = -delta[rooted_type((i, u, v, yz, yw, zw))]
    a, b = u + 2 * yz, v + 2 * yw
    if a <= b:
        h += transition(j, i, a, b)
    if i:
        h -= lam * C * (1 - (j > 1) * Q(7 - j, 6))
    return integer(h)


@cache
def outside(j, k, l, n, yz, yw, zw):
    b = Q(0)
    if j == 0:
        b -= L * C
        if not yz and k:
            b += L * C * Q(7 - k, 7) * (Q(10, 3) - Q(25, 9) * (1 - yw))
    b *= lam
    if j == 0 and not k and not yz:
        b -= C * (charge[-2] + (charge[-1] - charge[-2]) * (1 - yw) * (1 - zw))
    b -= dot("scalar", k, l) + dot("centred", k, l) * (n - Q(k * l, 7))
    b -= dot(f"pivot{j}", 2 * k + yz, 2 * l + yw)
    return integer(b)


@cache
def two_members(first, second):
    # y and z test the two identical factors, w tests the optional d.
    first_y, first_z, first_w = [first >> i & 1 for i in range(3)]
    second_y, second_z = [second >> i & 1 for i in range(2)]
    cost = Q(0)
    for r, s, power, weight in cert["extensions"]:
        a = first_y * (1 + s * (1 - second_y)) - r
        b = first_z * (1 + s * (1 - second_z)) - r
        cost += weight * a * b * (first_w if power else 1)
    return integer(C * cost / 6)


@cache
def score(seq, yz, yw, zw):
    j, k, l = (sum(x >> a & 1 for x in seq) for a in range(3))
    n = sum(x & 6 == 6 for x in seq)
    return (
        7 * outside(j, k, l, n, yz, yw, zw)
        + sum(incident(j, x, yz, yw, zw) for x in seq)
        - sum(two_members(a, b) for a, b in permutations(seq, 2))
    )


def continuous(allowance):
    # Expand directly in d^a u^b (1-u)^c and check all six affine choices.
    D = Q(8280981029, 2500000)
    A = Q(14554831, 10000)
    B = Q(26244875, 10000)
    assert A <= B <= 2 * A and C > 0 and lam >= 0

    def terms(coeff):
        return [
            (a + b, 0, b, y)
            for (a, b), y in zip(
                [
                    (0, 0),
                    (1, 0),
                    (0, 1),
                    (2, 0),
                    (1, 1),
                    (0, 2),
                    (3, 0),
                    (2, 1),
                    (1, 2),
                    (0, 3),
                    (4, 0),
                    (3, 1),
                    (2, 2),
                    (1, 3),
                    (0, 4),
                ],
                coeff,
            )
        ]

    # Bernstein coefficients of u^b (1-u)^c on [lo,hi] in degree ten.
    @cache
    def factors(lo, hi, b, c):
        vec = [Q(1)]
        for p, q in [(lo, hi)] * b + [(1 - lo, 1 - hi)] * c + [(1, 1)] * (10 - b - c):
            vec = [p * x + q * y for x, y in zip(vec + [0], [0] + vec)]
        return [v / comb(10, i) for i, v in enumerate(vec)]

    def check(poly, x=Q(0), y=Q(1), z=Q(0), w=Q(1), depth=0):
        assert depth < 40
        # Group by power of d before forming the tensor product.
        part = [[Q(0)] * 11 for _ in range(11)]
        for a, b, c, k in poly:
            assert 0 <= a <= 10 and 0 <= b + c <= 10
            part[a] = [p + k * q for p, q in zip(part[a], factors(z, w, b, c))]

        def good():
            for i in range(11):
                row = [factors(x, y, a, 0)[i] for a in range(11)]
                for col in zip(*part):
                    if sum(v * t for v, t in zip(row, col)) < 0:
                        return False
            return True

        if good():
            return 1
        if depth % 2 == 0:
            mid = (x + y) / 2
            return check(poly, x, mid, z, w, depth + 1) + check(
                poly, mid, y, z, w, depth + 1
            )
        mid = (z + w) / 2
        return check(poly, x, y, z, mid, depth + 1) + check(
            poly, x, y, mid, w, depth + 1
        )

    weight = terms(cert["weight"])
    print("weight boxes", check(weight), flush=True)
    base = [(0, 0, 0, allowance)]
    base.extend((a + 6, b, c + 6, mixed * k) for a, b, c, k in weight)
    for coeff in cert["moment"]:
        base.extend((a, b, c, -k) for a, b, c, k in terms(coeff))
    for n, q in zip([1, 3, 5], cert["null"]):
        for i in range(n + 1):
            k = q * comb(n, i) * Q(-1, 2) ** (n - i)
            base.extend([(i, 0, 0, -k), (i + 1, 0, 0, k)])
    q = cert["null"][-1]
    base.extend([(1, 0, 1, -q), (2, 0, 0, -q), (1, 0, 0, q)])
    for a, b in [(0, L * A), (2 * A - B, L * (B - A)), (B, 0)]:
        for c, e in [(D, 0), (0, L * D)]:
            poly = base + [
                (6, 6, 0, lam * a),
                (6, 7, 0, lam * b),
                (6, 0, 6, lam * c),
                (6, 0, 7, lam * e),
            ]
            leaves = []
            for u, v in [(0, A), (2 * A - B, B - A), (B, 0)]:
                edge = [
                    (7, 7, 0, v * charge[-2]),
                    (8, 8, 0, v * (charge[-1] - charge[-2])),
                ]
                for r, s, power, coef in cert["extensions"]:
                    k = int(power) + 5
                    edge.extend(
                        (k + degree, 5, miss, u * coef * term)
                        for degree, miss, term in [
                            (2, 0, 1),
                            (2, 1, 2 * s),
                            (2, 2, s * s),
                            (1, 0, -2 * r),
                            (1, 1, -2 * s * r),
                            (0, 0, r * r),
                        ]
                    )
                leaves.append(check(poly + edge))
            print("affine choice boxes", leaves, flush=True)


def counts(m):
    for a in range(m + 1):
        for b in range(m + 1 - a):
            for c in range(m + 1 - a - b):
                yield (a, b, c, m - a - b - c)


@lru_cache(None)
def split_matrix(m, i, j):
    # Replace vertex i by midpoint of ij. Each of its occurrences gets a fair choice.
    slots = {t: k for k, t in enumerate(counts(m))}
    rows = []
    for a in slots:
        entries = []
        for r in range(a[i] + 1):
            b = list(a)
            b[i] -= r
            b[j] += r
            entries.append((slots[tuple(b)], comb(a[i], r) << (m - a[i])))
        rows.append(entries)
    return rows


def simplex(coeff, m):
    scale = lcm(*(v.denominator for v in coeff))
    corner = [k for k, t in enumerate(counts(m)) if m in t]

    def visit(net, vertices, depth):
        if min(net) >= 0:
            return 1
        if depth > 72 or min(net[k] for k in corner) < 0:
            k = min(range(4), key=lambda a: net[corner[3 - a]])
            raise ArithmeticError("unresolved simplex", depth, vertices[k], 1 << depth)

        def distance(pair):
            i, j = pair
            return sum((a - b) ** 2 for a, b in zip(vertices[i], vertices[j]))

        a, b = max(combinations(range(4), 2), key=distance)
        total = 0
        for i, j in [(a, b), (b, a)]:
            v = [[2 * x for x in row] for row in vertices]
            v[i] = [x + y for x, y in zip(vertices[i], vertices[j])]
            sub = [sum(net[k] * w for k, w in row) for row in split_matrix(m, i, j)]
            total += visit(sub, v, depth + 1)
        return total

    return visit(
        [int(v * scale) for v in coeff],
        [[int(i == j) for j in range(4)] for i in range(4)],
        0,
    )
