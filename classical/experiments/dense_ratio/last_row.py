"""Check the last-row substitution and the remaining interval from envelope.cpp."""
from fractions import Fraction as F
from pathlib import Path
import re
import sys

def check(condition):
    if not condition:
        raise ArithmeticError("comparison failed")

def log_lower(base):
    z = (base-1)/(base+1)
    check(0 < z < 1)
    return 2*sum(z**i / i for i in range(1, 47, 2))

lines = sys.stdin.read().splitlines()
check(len([x for x in lines if x.startswith("covered ")]) == 1)
scale = 10**14
raw = Path(__file__).with_name("envelope.cpp").read_text()
section = raw.split("constexpr Plane planes[]={")[1].split("};")[0]
planes = [(F(a)/scale, F(b)/scale) for a, b in re.findall(r"\{(\d+),(\d+)\}", section)]
check(len(planes) == 18)
outer = [s.split() for s in lines if s.startswith("outer ")]
check([int(row[1]) for row in outer] == list(range(9,18)))
extra = []
for row in outer:
    a, b = planes[int(row[1])]
    u, v, h, j, certified = [F(t)/scale for t in row[2:7]]
    check(j < a < v)
    check((u*(a-j) + h*(v-a))/(v-j) <= certified <= b)
    extra.append((a, certified))

d = next(x.split() for x in lines if x.startswith("diagonal "))
rate = F(d[3])/scale
check(rate == (F(d[1])+F(d[2]))/scale)
w = F(next(x.split()[2].rstrip(",") for x in lines if x.startswith("last weight ")))/scale
check(w > 0)
a = F("1.06")
def transfer(b):
    return rate - (dict(planes)[a]-b)/(1+w)

sharp = transfer(dict(extra)[a])
check(sharp < F("1.228635305") < log_lower(F("3.41657")))
print("unconditional exponent", sharp, float(sharp))

b = F(".31802")
def gap(x, r):
    return x + dict(planes)[x]*r - a - b*r
check(gap(F("1"), F("2.10")) <= 0 and dict(planes)[F("1")] > b)
check(gap(F("1.1"), F("2.48")) <= 0 and dict(planes)[F("1.1")] < b)
check(transfer(b) < F("1.228176") < log_lower(F("3.415")))
print("conditional exponent", float(transfer(b)))

r = F("2.28")
best = min(min(u+r*v,v+r*u) for u,v in planes+extra)
check(best > a + b*r)
print("shortfall at ratio 2.28 for the proposed line", float(best-a-b*r))
