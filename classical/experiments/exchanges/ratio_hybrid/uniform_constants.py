"""Rational checks for the constants in the uniform Ramsey draft."""
from fractions import Fraction as F
from math import factorial
def exp_pos(x):
    assert 0 <= x <= 2
    p = sum(x**j / factorial(j) for j in range(41))
    return p, p + x**41 / factorial(41) / (1 - x/42)

E, Eu = exp_pos(F(1))
# log(e/(e-1)) = sum_{j>=1} exp(-j)/j.
C = sum(1/(j*Eu**j) for j in range(1,41))
Cu = sum(1/(j*E**j) for j in range(1,41)) + 1/(41*E**41*(1-1/E))
assert F(".458675145") < C < Cu < F(".458675146")
assert F("2.71828") < E < Eu < F("2.71829")
a0,a1 = F("1.2100"),F("1.2101")
assert 2*a0+1/exp_pos(a0)[0]<E and 2*a1+1/exp_pos(a1)[1]>Eu
tau = lambda a: 2-1/(a+1)
assert tau(a1)<F("1.548")
h = F(1,253)
d = F("2.99")
rmin,rmax = 1/(Eu-2),1/(E-2)
Bmax = 1-1/Eu
left = d-d*d*h/2+(rmin-1)*(1-2*d*h)/(2*Bmax)
right = rmax*Eu**2*Bmax/2
assert left>F("3.273") and right<F("3.255")
z = F(249,251)
geom = lambda p: (1-z**p)/(1-z)
u = (1+z)*(F(".15")+F(".14")*geom(3)+(C-F(".44769"))*geom(100))
assert u>F("2.58")
assert F(".00769")-4*F(".14")**3/(27*F(".37")**2)>F(".0047")
assert F(1,6)/(1-F(".33")**2)<F(".19")
assert 2*sum(F(1,3)**j/j for j in range(1,32,2))>F("1.386294")/2
print("critical a in",float(a0),float(a1),"threshold <",float(tau(a1)))
print("degree margins",float(left),float(right),"sparse slope >=",float(u))
for r in (1,1.5,2,3,5,10,20,50,100,250):
    y=(F(r)-1)/(F(r)+1)
    gain=F(".15769")+F(".15")*y+F(".14")*y**3+(C-F(".44769"))*y**100
    print(r, int(gain*10**6)/10**6)
