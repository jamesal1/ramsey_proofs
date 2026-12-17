"""Cross-check every scaled eleven-position residual. Run after make on Linux."""
import hashlib
from pathlib import Path
import subprocess
import tempfile

import verify
from fractions import Fraction

HERE = Path(__file__).resolve().parent
LEAN = HERE / "lean"
Z = 42 * 9 * 4 * 1000 * 10**24 * 10000 * 5040


def main(tmp):
    exe = tmp / "k4_cover"
    subprocess.run(["g++", "-O3", "-std=c++17", HERE / "k4_cover.cpp", "-o", exe],
                   check=True)
    subprocess.run([exe], check=True, cwd=tmp)
    totals, counts, best = verify.run(tmp / "k4_cover.bin")
    expected = []
    for v, n in zip(totals, counts, strict=True):
        scaled = Fraction(int(v) * Z, 7 * verify.t.den)
        delta = scaled * best.denominator - 24 * int(n) * best.numerator * Z
        assert delta.denominator == 1
        expected.append(int(delta))
    libs = ["Fast89", "FastEight", "FastCover", "FastScore"]
    path = tmp / "residuals"
    subprocess.run(["lake", "env", "lean",
                    *(f"--load-dynlib=.lake/build/lib/libcomparison_{x}.so" for x in libs),
                    "--run", "Dump.lean", path], check=True, cwd=LEAN)
    with path.open() as f:
        actual = sorted(map(int, f))
    assert len(actual) == 396944 and actual == sorted(expected)
    digest = hashlib.sha256("".join(f"{x}\n" for x in actual).encode()).hexdigest()
    print("Identical residual multisets", len(actual), "zeros", actual.count(0))
    print("SHA-256", digest)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    with tempfile.TemporaryDirectory() as folder:
        main(Path(folder))
