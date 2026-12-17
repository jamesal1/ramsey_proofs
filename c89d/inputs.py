"""Decode the three published arrays of square factors for inputs.cpp."""

import hashlib
import json
import lzma
import subprocess
import sys
import urllib.request
from itertools import combinations, permutations
from pathlib import Path

HERE = Path(__file__).resolve().parent
sources = {
    "pinho.xz": (
        "rpinho/math-certificates/603b40c6fee0f0c8a5b6cfa2b07f6f96545fb857/c89c/round3/certificates/c6_ordered_type8.cert.xz",
        "6fc1a65ed64022e891261364bb931117d077149fca4574fda3d187d748d516a3",
    ),
    "cert_F57_g1.json": (
        "lluiseriksson/ramsey-k7-flag-cascade/dc9778a20f79ed56660affa17f30a622a7f49683/certificates/cert_F57_g1.json",
        "a0d639b7b4f658d99894dff18c41fdf817aefe7b3dd98aea7963316c7be1a7f3",
    ),
    "cert_F57_g2.json": (
        "lluiseriksson/ramsey-k7-flag-cascade/dc9778a20f79ed56660affa17f30a622a7f49683/certificates/cert_F57_g2.json",
        "b2947b1d502a8ac6e37d82ef61363930a912a04894668c57ca409e70a687d62f",
    ),
}


def fetch(folder):
    folder.mkdir(parents=True, exist_ok=True)
    for name, (url, digest) in sources.items():
        path = folder / name
        if not path.exists():
            with urllib.request.urlopen(
                "https://raw.githubusercontent.com/" + url, timeout=120
            ) as f:
                raw = f.read()
            assert hashlib.sha256(raw).hexdigest() == digest
            path.write_bytes(raw)
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest


def bit(i, j):
    return max(i, j) * (max(i, j) - 1) // 2 + min(i, j)


def perm(g, p):
    return sum(
        ((g >> bit(p[i], p[j])) & 1) << bit(i, j)
        for i in range(len(p))
        for j in range(i)
    )


def expand(reps, k, t):
    out = {}
    for i, g in enumerate(reps):
        for tail in permutations(range(t, k)):
            a = perm(g, tuple(range(t)) + tail)
            assert out.setdefault(a, i) == i
    return out


def pinho(path):
    lines = iter(lzma.decompress(path.read_bytes()).splitlines())
    assert list(map(int, next(lines).split())) == [
        8,
        6,
        10**12,
        340,
        8280981029,
        250000000000000,
        -2,
    ]
    yield b"8 340 0"
    for _ in range(340):
        t, m, r, d, h, mode, c = map(int, next(lines).split())
        assert t + 2 * m == 8 and mode == 1
        reps = list(map(int, next(lines).split()))
        assert len(reps) == d
        flags = expand(reps, t + m, t)
        yield header(t, c, r, d, h, flags)
        for _ in range(h):
            yield next(lines)
    assert not any(s.strip() for s in lines)


def header(t, c, r, d, h, flags):
    parts = [t, c, r, d, h, len(flags)]
    for a, v in flags.items():
        parts.extend((a, v))
    return " ".join(map(str, parts)).encode()


def representatives(k, t, r):
    # Eriksson numbers free edges in lexicographic order, modulo
    # permutation of the extension only. First occurrence fixes the ID.
    edges = [(i, j) for i, j in combinations(range(k), 2) if j >= t]
    seen = set()
    for w in range(1 << len(edges)):
        a = r + sum(((w >> i) & 1) << bit(u, v) for i, (u, v) in enumerate(edges))
        if a in seen:
            continue
        seen.update(expand([a], k, t))
        yield a


def ordered_type(g, t):
    # The original enumeration sorts roots by degree, then minimizes
    # the lexicographic-edge bit mask within each degree class.
    edges = list(combinations(range(t), 2))
    deg = [sum((g >> bit(i, j)) & 1 for j in range(t) if j != i) for i in range(t)]

    def code(p):
        return sum(((g >> bit(p[i], p[j])) & 1) << k for k, (i, j) in enumerate(edges))

    p = min(permutations(range(t)), key=lambda p: ([deg[i] for i in p], code(p)))
    return perm(g, p)


def eriksson(path, price):
    obj = json.loads(path.read_bytes())
    assert obj["D_FAC"] == 10**8 and not obj["mu_nums"]
    yield f"7 39 {price}".encode()
    types = {
        t: [ordered_type(g, t) for g in representatives(t, 0, 0)] for t in (1, 3, 5)
    }
    for z in obj["blocks"]:
        t = z["t"]
        k = (7 + t) // 2
        r = types[t][z["tau"]]
        reps = list(representatives(k, t, r))
        assert len(reps) == z["nf"]
        yield header(t, 0, r, len(reps), len(z["R"]), expand(reps, k, t))
        for row in z["R"]:
            assert len(row) == len(reps)
            yield " ".join(map(str, row)).encode()


def replay(folder, exe):
    fetch(folder)
    for price in (1, 2, 0):
        lines = (
            eriksson(folder / f"cert_F57_g{price}.json", price)
            if price
            else pinho(folder / "pinho.xz")
        )
        subprocess.run([exe], input=b"\n".join(lines) + b"\n", check=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    replay(Path(sys.argv[1]), sys.argv[2])
