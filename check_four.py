"""Exact finite checks for the four-coordinate spectrum. Run python -B check_four.py."""

from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise SystemExit("Run without -O so that the checks are enabled.")


def maps(g):
    # Matrices act by t -> (a*t+b)/(c*t+d). H is scaled by g-1.
    return (g, 0, 1, -1), (g-1, 2, 0, 1), (g*g-g+1, -2, 0, g-1)


def compose(x, y):
    a, b, c, d = x
    p, q, r, s = y
    return a*p+b*r, a*q+b*s, c*p+d*r, c*q+d*s


def polynomial(x):
    a, b, c, d = x
    return c, d-a, -b


def root_bounds(x):
    """Enclose the unique fixed point above 1 by rounding the radical down."""
    a, b, c = polynomial(x)
    assert a > 0 and a+b+c < 0
    scale = 10**16
    rad = (b*b - 4*a*c)*scale**2
    k = isqrt(rad)
    lo = Q(k - b*scale, 2*a*scale)
    hi = lo if k*k == rad else lo + Q(1, 2*a*scale)
    assert 1 < lo and (a*lo+b)*lo+c <= 0 <= (a*hi+b)*hi+c
    return lo, hi


def pairs(g, last):
    """Maps defining A_{s+1} and B_s, starting with s=1."""
    M, L, H = maps(g)
    x, y = M, compose(M, M)
    for s in range(1, last+1):
        x = compose(L, x)
        yield s, x, y
        y = compose(H, y)


def ratios(g, last):
    """Yield rational bounds for A_{s+1}/B_s."""
    for s, x, y in pairs(g, last):
        al, ah = root_bounds(x)
        bl, bh = root_bounds(y)
        yield s, al/bh, ah/bl


def interval(lo, hi, digits=8):
    """Outward decimal rounding using only integer arithmetic."""
    scale = 10**digits
    left = lo*scale // 1
    right = -((-hi*scale) // 1)
    assert left >= 0
    return "[" + ", ".join(f"{n//scale}.{n%scale:0{digits}d}" for n in (left, right)) + "]"


def check_components():
    # The coefficients of the two fixed-point equations have degree <= 3
    # in g. Equality at four distinct integers verifies the s=2 identity.
    for g in range(4, 8):
        M, L, H = maps(g)
        assert polynomial(compose(L, compose(M, M))) == polynomial(compose(H, M))
    print("Fixed-point equations for L M^2 and H M coincide.")
    print("g  first overlap  A_s/B_(s-1)               A_(s+1)/B_s")
    for g, count in [(4, 4), (5, 6), (10, 20), (20, 55), (50, 189), (100, 453)]:
        for s, lo, hi in ratios(g, count):
            if s < count:
                assert lo > 1, (g, s)
                previous = lo, hi
            else:
                assert hi < 1, (g, s)
                print(f"{g:3} {s:8}   {interval(*previous)}   {interval(lo, hi)}")


def residuals(g, s):
    """Polynomial inequalities bracketing both roots to two leading terms."""
    _, x, y = list(pairs(g, s))[-1]
    al = g**(s+1) - s*g**s
    ah = al + (s+1)**2*g**(s-1)
    bl = g**s + g**(s-1)
    bh = bl + (s+1)*g**(s-2) if s >= 2 else bl

    def p(m, t):
        a, b, c = polynomial(m)
        return (a*t+b)*t+c

    return -p(x, 1)-1, -p(y, 1)-1, -p(x, al), p(x, ah), -p(y, bl), p(y, bh)


def check_fixed_indices():
    # Each residual has degree <= 3s+2. The A equation has leading
    # coefficient 1 and linear coefficient of degree <= s+1. For B the
    # corresponding degrees are s and <= 2s. Newton interpolation at 50
    # gives sum_i Delta^i f(50) binom(g-50,i). Each binomial is nonnegative
    # for real g >= 100 because i <= 20. Both leading coefficients are
    # positive, so these signs enclose the unique roots above 1.
    for s in range(1, 7):
        degree = 3*s+2
        values = [residuals(g, s) for g in range(50, 51+degree)]
        for column in zip(*values):
            while column:
                assert column[0] >= 0
                column = [b-a for a, b in zip(column, column[1:])]
    # A/g^s = g-s+O(1/g), B/g^s = 1+1/g+O(1/g^2).
    print("Certified limits g - A_(s+1)/B_s -> s+1 for s=1..6.")
    # The following narrower error bars are checked only at the samples.
    for g in (10**2, 10**4, 10**8):
        print(f"g={g}, bounds on g - A_(s+1)/B_s")
        for s, lo, hi in ratios(g, 6):
            # At s=1 the constant 3 in A_2^2-(g^2-g+3)A_2+2=0
            # contributes to the first correction, which is 5/g.
            error = Q(6 if s == 1 else (s+1)**2, g)
            assert s+1-error < g-hi <= g-lo < s+1
            print(f"  s={s}  {interval(g-hi, g-lo)}")


def cycle(g, s):
    """Two marked excursions at cyclic distances 1 and s, with t=(p+d)/p."""
    assert g >= 4 and s >= 2
    T = Q(g**(s+1)-1, g-1)
    initial = [Q(1), T-1, T-1, g*T-(T-1)]
    row = initial.copy()
    ranks, band, adjacent, starts = [], [], [], []

    def move(j, end):
        if ranks and ranks[-1] < j:
            assert row[ranks[-1]] == row[j], "illegal upward switch"
        assert end > row[j]
        ranks.append(j)
        row[j] = end
        assert row == sorted(row) and row[0] > 0
        # Both quotients are monotone on each single-coordinate leg.
        band.append(sum(row[2:])/sum(row[:2]))
        adjacent.append(sum(row)/row[0])

    for i in range(s+1):
        marked = i in (0, 1)
        p, d, third, z = row
        mass = p+d
        t = mass/p
        starts.append(t)
        assert d == third and d+z == g*mass
        new_d = g*mass - (d if marked else p)
        move(2, z)
        move(3, g*g*mass-new_d)
        if not marked:
            move(2, new_d)
        assert band[-1] == g*g and adjacent[-1] == (1+g*g)*t
        if marked:
            move(0, d)
        move(1, new_d)
        assert band[-1] == g and sum(row[:2]) == g*mass
        assert sum(row[:2])/row[0] == (g*t/(t-1) if marked else g*t)

    assert row == [g**(s+1)*v for v in initial]
    assert ranks[-1] < ranks[0] and row[ranks[-1]] == row[ranks[0]], "illegal seam"
    assert (min(band), max(band)) == (g, g*g)
    assert max(starts) == T and max(adjacent) == (1+g*g)*T
    print(f"g={g}, gaps 1 and {s}, {len(ranks)} legs, max t={T}, W={max(adjacent)}")


if __name__ == "__main__":
    check_components()
    check_fixed_indices()
    for g, s in [(4, 2), (Q(9, 2), 3), (10, 6)]:
        cycle(g, s)
    print("All rational checks passed.")
