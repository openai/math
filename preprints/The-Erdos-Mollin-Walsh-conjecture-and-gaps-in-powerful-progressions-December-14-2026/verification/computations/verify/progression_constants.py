"""Rational enclosures for the inequalities in Section 15 and ranges in Section 16."""
if not __debug__:
    raise RuntimeError("Assertions are required")

from fractions import Fraction as Q
from math import factorial, isqrt


class Interval:
    def __init__(self, lo, hi=None):
        self.lo = Q(lo)
        self.hi = self.lo if hi is None else Q(hi)
        assert self.lo <= self.hi

    def __add__(self, other):
        y = box(other)
        return Interval(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-box(other))

    def __rsub__(self, other):
        return box(other) + (-self)

    def __mul__(self, other):
        y = box(other)
        products = [a*b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return Interval(min(products), max(products))

    __rmul__ = __mul__

    def __truediv__(self, other):
        y = box(other)
        assert y.lo > 0
        return self * Interval(1/y.hi, 1/y.lo)

    def __rtruediv__(self, other):
        return box(other) / self

    def __lt__(self, other):
        return self.hi < box(other).lo

    def __gt__(self, other):
        return self.lo > box(other).hi

    def __str__(self):
        # Outward rounding of the printed endpoints at 12 decimal places.
        scale = 10**12
        def show(i):
            sign = "-" if i < 0 else ""
            return f"{sign}{abs(i)//scale}.{abs(i)%scale:012d}"
        return f"[{show(self.lo*scale//1)}, {show(-(-self.hi*scale//1))}]"


def box(x):
    return x if isinstance(x, Interval) else Interval(x)


def sqrt(x):
    x = Q(x)
    scale = 10**18
    n = isqrt(x*scale**2//1)
    return Interval(Q(n, scale), Q(n+1, scale))


def log(x, terms=16):
    def small(t):
        assert 1 <= t <= 2
        z = (t-1)/(t+1)
        p = sum(2*z**j/j for j in range(1, 2*terms, 2))
        # Even the looser tail used in the progression proof suffices.
        tail = 2*z**(2*terms+1)/(1-z*z)
        return Interval(p, p+tail)

    def endpoint(t):
        assert t > 0
        power = 0
        while t > 2:
            t /= 2
            power += 1
        while t < 1:
            t *= 2
            power -= 1
        return small(t) + power*small(Q(2))

    return Interval(endpoint(box(x).lo).lo, endpoint(box(x).hi).hi)


def atan_partial(x, n):
    return sum((-1)**j * x**(2*j+1)/(2*j+1) for j in range(n))


# Machin's identity and the trapezoid bound on the harmonic tail.
pi_lower = Q("3.14159")
gamma_lower = Q("0.57720")
assert 16*atan_partial(Q(1, 5), 6) - 4*atan_partial(Q(1, 239), 1) > pi_lower
assert sum(Q(1, i) for i in range(1, 101)) - log(100, 20) - Q(1, 200) > gamma_lower
# Both frequency intervals have 2/a < 10.
assert Q("1.4") < log(5)

H, delta = Q("27.4"), Q(".00009")
L2, L3 = log(2), log(3)
s = 2/sqrt(3)
A0 = 2-s-7/(6*sqrt(3))
cubic, higher = Q("3.09")*A0, Q("1.801")*A0
assert Q(".17172414756") < A0 < Q(".17172414757")
# The Taylor sum is below exp(H/6).
assert log(Q("1.99")) + H > 3*log(1/delta)
exp_lower = sum((H/6)**j/factorial(j) for j in range(41))
assert 2/exp_lower < Q(1, 2)
frame_error = 4*s*Q(6, 5)*H/exp_lower
rho = (Q(".58")*H-log(6))/2 - s*((H+L2)/12 + delta/2 + L2/2)
assert s/12 < Q(".29")
assert rho > Q("3.9")
print("Frame error upper estimate", frame_error, "stability lower estimate", rho)

for new in (False, True):
    b = 1+sqrt(Q(5, 8)) if new else sqrt(3)
    theta = Q("-.9752" if new else "-.962")
    a = 3/(8*b)
    ratio = b/a
    assert a < Q(1, 2) and b > Q(3, 2)
    assert 2/a < 10 and ratio < 9
    if new:
        assert Q("8.54970354") < ratio < Q("8.54970355")
        assert 1/(8*a) - 1/b > 0
        x = Interval("8.54970354", "8.54970355")
    else:
        x = Interval(8)
    psi = (x*(1-gamma_lower+log(x/(x-1), 20))+log(x-1, 20))/(2*(x-1))
    theta_bound = psi - (log(2*pi_lower, 20)+1)/2
    assert theta_bound < Q("-.97522" if new else "-.96204") < theta
    print("\nb", b, "ratio", ratio, "theta upper estimate", theta_bound)
    B, R = log(ratio), 1/a-1/b
    Y = 2-2/b
    A = Y-R/6
    if new:
        assert Q(".18030851129") < A < Q(".18030851130")
    print("B", B, "R", R, "Y", Y, "A", A)
    assert R/2 < Q("3.9")
    assert frame_error < Q("1.58") < R*log(Q(3, 2))
    # m(J_inf-J_m) decreases with m, so m=3 and the limiting slope suffice.
    J3, J4, Jinf = 2*s*sqrt(Q(8, 9))-2/b, 2*s*sqrt(Q(15, 16))-2/b, 2*s-2/b
    assert 3*(J3-Y) > Q(".53197") > cubic
    assert Jinf-Y > higher
    assert Y < R/2 and 3*Y+cubic-2*J4 < R/2
    # k=12 gives log(6), and 2D_F gives log(12).
    C = R*(log(6)+log(12)+B+4*theta+L2/6+L3/2+delta)
    # For even D, the combined extra term after replacing D_odd by D
    # is R log 2 times (1-1/6-5 v_2(D)/6), at most zero.
    losses = (0, R, R/2, 2*Y-Jinf, 3*Y+cubic-2*Jinf)
    rounded = ("13.436237 16.35881 14.89752 13.8339 13.9872" if new else
               "12.823642 15.625 14.22431 13.1952 13.3491")
    limits = list(map(Q, rounded.split()))
    slope = 5*R/(6*(A+higher))
    assert slope > 7 and (A+higher)/(Y+higher) < Q(".42")
    assert limits[0]/(A+higher) > Q("26.66")
    assert Q("26.66")+6*L2 > H
    for index, (loss, limit) in enumerate(zip(losses, limits)):
        actual = C+loss*L2
        assert actual < limit
        if new and index == 2:
            assert Q("14.8975195") < actual < Q("14.8975196")
        # D>=2 when index=0, so log D contributes at least log 2.
        assert limit/(A+higher)+(slope-1)*(L2 if index == 0 else 0) > H
        print("C2", actual, "<", rounded.split()[index])
    if not new:
        assert limits[4]/(A0*L2) < Q("112.15")
        assert (limits[0]+5*R*L2/6)/(A0*L2) < Q("127.35")
    else:
        # The simple prime factor and gap bounds.
        assert 2*Y/R < 1
        assert 2*limits[1]/R < Q("7.7597") < log(2345)
        assert 2*limits[2]/R < Q("7.0666") < log(Q(2345, 2))
        assert limits[4]-cubic*L2 < limits[3]
        assert 2*limits[3]/R < Q("6.5621") < log(708)
        chi = 2*A/R
        beta = 3*chi/5
        assert 708**3 < 52**5 and Q(2345, 2)**3 < 70**5
        assert (Q(".7")-beta)*log(4) > log(Q(70, 52))
        print("chi", chi, "beta", beta)

print("All interval comparisons passed.")

# The final corollary uses the b=sqrt(3) specialization, also at small bases.
R0 = 7/sqrt(3)
assert 2*A0/R0 > Q(".08498")
for C, base in [("13.3491", 2), ("15.625", 3)]:
    assert 2*Q(C)/(R0*log(base)) < Q("9.531")
assert Q(".08498")*Q("2.801") > Q(".238")
assert Q(".08498")*Q("3.602") + Q("9.531") < Q("9.84")
assert Q(".238")/2 == Q(".119") and 1 + Q("9.84") + Q(".119") < 11
print("Non-Wieferich constants passed.")

# Compare twentieth powers to avoid rounding in the finite search ranges.
assert 2**2243 < (2**114)**20
assert 2**2547 < (3 * 2**126)**20
for d, height, b, a in [(1, 2**114, 2**19, 836),
                         (2, 3*2**126, 2518547, 2591)]:
    assert b**6 <= height < (b+1)**6
    assert 3*a**2 <= 4*d*b < 3*(a+1)**2
print("Both search bounds and parameter ranges verified.")
