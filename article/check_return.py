"""Exact algebra checks for the spectral comparison. Run with python3."""
from fractions import Fraction as F


def shift(poly, constant):
    """Multiply a chain expansion by y + constant."""
    out = {}
    for j, value in poly.items():
        for k, factor in ((j + 1, 1), (j, constant), (j - 1, 1)):
            if k >= 0:
                out[k] = out.get(k, 0) + factor * value
    return {k: v for k, v in out.items() if v}


def square_difference(h):
    out = {}
    for i, x in ((h, 1), (h-2, -1)):
        for j, y in ((h, 1), (h-2, -1)):
            for k in range(abs(i-j), i+j+1, 2):
                out[k] = out.get(k, 0) + x*y
    return {k: v for k, v in out.items() if v}


def chain(z, j):
    if z == 1:
        return j+1
    return (z**(j+1)-z**(-j-1))/(z-1/z)


def sh(z):
    return (z-1/z)/2


qmin = F(17, 10)
assert qmin**30 > 61
for q, z in [(qmin, F(14,10)), (F(4), F(2)), (F(3), F(29999, 10000)),
             (F(1000), F(50)), (F(9), F(8))]:
    assert q <= z*z < q*q
    delta, w = q+1/q, z*z/q
    y0 = w+1/w
    for j in [*range(30), 1999, 2001]:
        lhs = chain(z, j)**2 / chain(q, j)
        rhs = (sh(q)*sh(w)*chain(w, j) +
               sh((q/z)**(j+1))**2/chain(q, j))/sh(z)**2
        assert lhs == rhs
    for n in [30, 31, 2000, 2001]:
        h = (n-3)//2
        square = square_difference(h)
        assert square == {2*h: 1, 2*h-2: -1, 0: 2}
        H = shift(shift(square, -y0), -y0)
        assert max(H) < n and sum(map(abs, H.values())) <= 16*delta**2
        r = n+1-max(H)
        assert r in (2, 3)
        P = H
        for _ in range(r):
            P = shift(P, delta)
        assert max(P) == n+1 and P[n+1] == 1
        assert P.get(n, 0) == r*delta-2*y0 >= 0
        assert sum(map(abs, P.values())) <= 16*delta**2*(2*delta)**r
        assert chain(z,n+1)*chain(q,n-1) <= z/q*chain(z,n-1)*chain(q,n+1)
print("Exact constants, 160 moment identities and 20 return comparisons passed")
