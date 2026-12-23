"""Rational certificates for the index and spectral estimates. Run without -O."""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Run without -O to enable all certificate checks.")
from math import comb, isqrt, prod


def sqrt_up(x):
    return F(isqrt(int(x * 10**16)) + 1, 10**8)


def exp_lower(x):
    term = total = F(1)
    for i in range(1, 180):
        term *= x / i
        total += term
    return total


def log_upper(x):
    # Range reduction by powers of two, then the atanh series.
    j = 0
    while x >= 2:
        j += 1
        x /= 2
    assert 1 <= x < 2
    t = (x - 1) / (x + 1)
    return j * F(693148, 10**6) + 2 * sum(t**k/k for k in range(1, 20, 2)) + F(1,10**9)


def check_degree(a, d, E):
    assert 1 + 576*E*d*d*log_upper(32*E*d)**2 < exp_lower(6*a)


def width(x):
    return 2 + F(10001,10000)*sqrt_up(x)


def interval(a, h, P, r, t, b):
    w = width(h)
    V = w*w/8*(1+sqrt_up(log_upper(w/4)+F(1,1000))) + F(1,1000)
    D = V + F(1,4)
    assert w >= 4 and 4*D <= P and 2*int(2*D-1) < P
    for l in range(2*r+2, int(2*D-1)+1):
        assert l*(1-F(l-1,P)-F(l,P**2)) > V
    x = 2*a/width(a)-1
    y = [1,x,2*x*x-1,4*x**3-3*x][t]
    N = sum(2**j*comb(r,j)*comb(t,j) for j in range(min(r,t)+1))
    assert (1-F(N-1,P))/N-1/y**2 >= F(1,b)
    phi = prod(p-1 for p in range(2,P+1) if all(p%k for k in range(2,p)))
    check_degree(a, h-1, b*phi)
    margin = (1-F(N-1,P))/N-1/y**2-F(1,b)
    print(f"{a} to {h}: orbit inequality slack {float(margin):.7g}")


rows = [
    ('5.25','5.7',16,1,3,14), ('5.7','5.85',18,1,2,11),
    ('5.85','6.2',22,1,2,9), ('6.2','6.4',28,1,2,8),
    ('6.4','6.75',22,2,2,263), ('6.75','8',18,2,2,517),
    ('8','9.5',28,2,2,30), ('9.5','12',28,3,2,1640),
    ('12','16',40,4,1,506), ('16','20',40,6,1,1716),
    ('20','30',58,8,1,188), ('30','40',66,13,1,460),
    ('40','60',96,18,1,295)
]
a = F(21,4)
check_degree(a,a,40000*a*a)
for lo,hi,*args in rows:
    assert a == F(lo)
    interval(a,F(hi),*args)
    a = F(hi)
assert a == 60
# Large-index endpoints. W/sqrt(I) decreases and X/sqrt(I) increases.
w60 = width(a)
assert w60**2/4 + F(1,40000) + F(1,4) < F(41,100)*a
assert (2*a/w60-1)**2 > 2*a
assert F(1,1) / (4*F(41,100)) - F(1,2) > F(1,10)
assert log_upper(40*a) < a/2
assert a/2+(1+F(164,100)*a)*log_upper(F(4)) < 3*a
assert 40000*a*a < exp_lower(3*a)
assert 1+9216*a**4 < exp_lower(3*a)
q = F(17,10)
assert (q+1/q)**2 < F(21,4)
assert 256*F(135,100)**5*4*24/F(65,100) < 170000 < q**23
assert q**30 > 61
print('All 13 degree intervals and the spectral threshold passed.')
