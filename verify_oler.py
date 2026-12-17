#!/usr/bin/env python3
"""Arithmetic companion to OlerBoundary_revised.tex.
Run with Python 3.9 or later: python3 verify_oler.py

Python 3.9+ standard library only. All inputs are integers or decimal
strings. Endpoints are integers in units of 10^(-40). There is no floating
point arithmetic. This checks the finite numerical comparisons, not the
geometric reductions, the cell transfer, or the cited external results.
"""
from fractions import Fraction
from math import isqrt

SCALE = 10**40


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def ceil_div(a, b):
    require(b > 0, "nonpositive divisor")
    return -((-a) // b)


class Interval:
    """A closed rational interval with outward rounding."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        require(type(lo) is int and type(hi) is int and lo <= hi, "endpoints")
        self.lo, self.hi = lo, hi

    def __add__(self, other):
        other = q(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-q(other))

    def __rsub__(self, other):
        return q(other) + (-self)

    def __mul__(self, other):
        other = q(other)
        values = [a*b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Interval(min(values)//SCALE, ceil_div(max(values), SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = q(other)
        require(other.lo > 0, "divisor must be positive throughout")
        inv = Interval(SCALE**2//other.hi, ceil_div(SCALE**2, other.lo))
        return self * inv

    def __rtruediv__(self, other):
        return q(other) / self

    def __pow__(self, n):
        require(type(n) is int and n >= 0, "nonnegative integer powers only")
        out = q(1)
        for _ in range(n):
            out *= self
        return out


def q(value):
    if isinstance(value, Interval):
        return value
    require(type(value) in (int, str), "use int or str, never a float")
    x = Fraction(value) * SCALE
    return Interval(x.numerator//x.denominator, ceil_div(x.numerator, x.denominator))


def root(value):
    x = q(value)
    require(x.lo >= 0, "negative square root argument")
    high = isqrt(x.hi*SCALE)
    return Interval(isqrt(x.lo*SCALE), high + int(high**2 < x.hi*SCALE))


def greater(left, right, label):
    require(q(left).lo > q(right).hi, label)


def series(kind, x):
    """Hull of consecutive partial sums with 60 and 61 terms."""
    x = q(x)
    require(kind in ("atan", "sin", "cos"), "series")
    require(0 <= x.lo and x.hi < SCALE, "alternating series domain")
    term = q(1) if kind == "cos" else x
    total = q(0)
    for k in range(60):
        total += term
        term = -term*x*x
        if kind == "atan":
            term = term*(2*k+1)/(2*k+3)
        else:
            n = 2*k + (2 if kind == "sin" else 1)
            term = term / (n*(n+1))
    extra = total + term
    return Interval(min(total.lo, extra.lo), max(total.hi, extra.hi))


pi = 16*series("atan", q(1)/5) - 4*series("atan", q(1)/239)
rho = root(2)
R = 1/rho
omega = 3*(pi/2 - series("atan", 1/root(8))) - pi
b = (6*omega - pi)/(3*(4*pi - 20*omega))
tau = (rho*R**3/3 - (1+12*b)/(4*pi))/R**2
greater(b, ".03594", "b")
greater(tau, ".10553", "tau")


def radius(z):
    return 2*root(1-z*z)-1


def deficit(z):
    return 1-radius(z)**2


def polygon(m):
    return m*series("sin", pi/m)/series("cos", pi/m)


# The bounds below use the exact normalization in the revised manuscript.
sigma, contact = q(".10"), q(".194076")
s, u = 1-R, q(".33")


def V0(z):
    a = 2*z
    lens = pi*(1-a)**2*(a*a+2*a-3*(s-R)**2)/(12*a)
    return rho*(4*pi*s**3/3-lens)


def g(t):
    return rho*t**3/3 + q(".10553")*t*t


def cap(length, v=u):
    return (1-(length**2+v**2-R**2)/(2*length*v))/2


# Integral bound on the contribution of centers other than p.
base = 4*pi*(g(u)-3*R*(rho*u+q(".21106"))*(u-s)**2)


def V1_second(z):
    return base-4*pi*cap(2*z)*(g(u)-g(2*z-R))


def contact_polynomial(x):
    a = 1+x/2
    return (q(".52")-x)*(2*x*a*a+sigma*a)


def required(z):
    """The constant correction .004 is valid for every table right endpoint."""
    return deficit(z)+q(".004")+sigma*z-contact


def check_neighbors():
    alpha = 2*series("atan", root(q(3)/13))
    greater(alpha, ".895", "angle at L=1")
    greater(".961", 2*root(q(3)/13), "derivative")
    greater((1+root(5))/2, 2*q("1.26")/root(3), "angular range")
    greater(".895", q("1.922")*q(".26"), "decreasing upper bound")
    eight = 8-(8*q(".895")-2*pi)/(q("1.922")*q(".26"))
    greater("6.25", eight, "eight or more neighbors")
    budget = (7-q("6.6"))*q(".26")
    require(budget.lo == budget.hi == 104*SCALE//1000, "exact budget")
    greater(2*series("atan", q(1)/2), ".927", "arccos(3/5)")
    greater(".67", q(3)/5+q(2)*budget/3, "cosine argument")
    greater(".94", (q(2)/3)/root(1-q(".67")**2), "angular derivative")
    greater(7*q(".927")-2*q(".94")*budget, 2*pi, "seven neighbors")
    greater((12-q("6.6"))*b, contact, "new contact bound")


def check_projection():
    B5, B6, B7 = (polygon(m) for m in (5, 6, 7))
    greater(".094", B6-B7, "seven sides")
    greater((B5-B6)*radius(q(".4"))**2, ".094", "five sides, z=0.4")
    greater((B5-B6)*radius(q(".5"))**2, ".090", "five sides, z=0.5")
    greater(2*root(3)*q(".004"), 3*q(".004"), "polygon correction")
    greater(radius(q(".5"))**2-q(".004")-sigma/2, 0, "positive net weight")
    greater(q(".02")*q(".391"), ".004", "linear deficit estimate")


def check_low():
    # Positivity of the derivative of the contact polynomial on each subinterval.
    greater(2*q(".52")-4*q(".2"), sigma, "derivative for x <= 0.2")
    greater(2*q(".2")*q(".32"), sigma, "derivative for x >= 0.2")
    greater(contact, contact_polynomial(q(".21")), "initial contact interval")
    greater(2*q(".23205"), R-s, "proper lens begins")
    greater(1, 2*q(".355"), "proper lens ends")
    for left, right, level in [(".21", ".23", ".004"), (".23", ".26", ".008")]:
        a, c = q(left), q(right)
        greater(level, (contact_polynomial(c)-contact)*c/(q(".52")-c),
                "shortfall up to "+right)
        greater(V0(a*(1+a/2)), level, "lens at x="+left)
    x = q(".26")
    z = x*(1+x/2)
    require(z.lo == z.hi == q(".2938").lo, "height cutoff")
    greater(".77", 2*pi*rho*s**2, "lens derivative")
    greater(4*z*(2-1/root(1-q(".355")**2)), 1, "deficit derivative")
    end = q(".355")
    greater(V0(end), ".087", "lens at 0.355")
    greater(".085", deficit(end)+sigma*end-contact, "requirement at 0.355")


def check_rays():
    greater(rho/24, g(u), "volume on a long ray")
    greater(2*q(".355"), R, "first-hit regime")
    greater((2*q(".391"))**2, R**2+u**2, "cap threshold")
    greater(u, s, "first-hit cutoff")
    greater("1.26", R+u, "kissing cutoff")
    greater(".04", cap(q(1)), "cap at distance 1")
    greater(1/(4*u), q(".04")/q(".26"), "cap compared with kissing weight")
    greater(base, ".3324", "integrated cap bound")
    greater(base-2*pi*g(u), ".1537", "first branch")
    z = q(".391")
    greater(".1382", deficit(z)+sigma*z-contact, "requirement at 0.391")


# Endpoints in thousandths. The other three columns are in 10^(-5).
rows = [
    (391, 430, 23291, 20384, 2907),
    (430, 460, 27353, 25400, 1953),
    (460, 480, 30239, 28860, 1379),
    (480, 490, 31804, 30622, 1182),
    (490, 495, 32414, 31510,  904),
    (495, 500, 32665, 32403,  262),
]


def main():
    check_neighbors()
    check_projection()
    check_low()
    check_rays()
    print("Scalar comparisons passed. H_p <= 6.6, compensation 0.10*z, depth 0.05*d.")
    print("  left  right   available   required  difference")
    last = 391
    for left, right, low, high, gap in rows:
        require(last == left < right and right >= 400, "table interval coverage")
        last = right
        a, z = q(left)/1000, q(right)/1000
        amount, need = V1_second(a), required(z)
        unit = SCALE//100000
        require(amount.lo//unit == amount.hi//unit == low, "round down")
        require(ceil_div(need.lo, unit) == ceil_div(need.hi, unit) == high,
                "round up")
        require(low-high == gap and gap > 0, "positive printed margin")
        print(f" 0.{left:03d}  0.{right:03d}     0.{low:05d}    0.{high:05d}     0.{gap:05d}")
    require(last == 500 and min(r[-1] for r in rows) == 262, "final margin")
    print("All six rows passed. Smallest printed margin: 0.00262.")


if __name__ == "__main__":
    main()
