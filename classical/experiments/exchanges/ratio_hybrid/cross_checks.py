"""Rational margins for the transfer and growing divisor, plus dense inputs."""
from fractions import Fraction as F
from math import factorial

# For 1 <= x <= 4 use the positive series with u <= .6.
def loglo(x):
    assert 1 <= x <= 4
    u = (x-1)/(x+1)
    return 2*sum(u**i/i for i in range(1, 91, 2))

def entropy(r):
    return loglo(1+r) + r*loglo(1+1/r)

S = 10**14
a, b = F(76021478853545, S), F(46837784000304, S)
assert a+b < loglo(F(34164181, 10**7))
c = F(".157696")
for y in [F(0), F(".00004")]:
    assert (1+y)*a + (1-y)*b < 2*loglo(F(2))-y*y/(1-y*y)-c*(1-y)
assert F(".15769") + F(".15")*F(".00004") >= c
print("diagonal and uniform comparisons passed")

# (first coefficient in hundredths, second coefficient in units 1/S).
planes = [(96,36675223845385), (97,36158444686921), (98,35648024913444),
          (99,35146896536225), (100,34651589999664), (101,34171132495849),
          (102,33696265910546), (103,33229764186571), (104,32768708161067),
          (105,32321032507082), (106,31874713263622), (107,31443469171342),
          (108,31013488421441), (110,30184100000000), (114,28599200000000)]
def goal(r):
    return F(".216") + F(".045")*(r-2)
def gap(i, p):
    r = F(i,100)
    return entropy(r)-goal(r)-F(p[0],100)-r*F(p[1],S)

gaps = [max(min(gap(i,p),gap(i+1,p)) for p in planes) for i in range(200,250)]
assert min(gaps) > 0
print("fixed ratio intervals", len(gaps), "least margin >", int(10**8*min(gaps))/10**8)
assert max(gap(228,p) for p in planes)+goal(F("2.28"))>F(".23026")

alpha = F(".42")
assert 2*alpha+F("1.01")*F(".15") < 1
assert 2*F("1.01")/alpha < F("4.85") < F("4.9")
assert F("4.9")/5 == F(".98")
assert F(".15")*F("4.9") < 1
assert F("1.004")+F(".006") == F("1.01")
print("growing divisor margins passed")

# Transfer estimates. Calculate a rational enclosure of e.
e0 = sum(F(1,factorial(i)) for i in range(30))
e1 = e0 + F(2,factorial(30))
s0,s1 = 1/(e1-2),1/(e0-2)
B1 = 1-1/e1
h=F(1,253)
d=F("2.99")
assert d-d*d*h/2+(s0-1)*(1-2*d*h)/(2*B1)-s1*e1**2*B1/2>F(".018")
assert d+1/B1<5
assert 1+ s1 < 3
assert 100*(1-F("1.4")-1)+F("1.7")**2/2+8<0
print("transfer margins passed")
