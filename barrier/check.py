"""Exact rational tangent certificates for a specified two-kernel model.
Run with --generate to regenerate. With no arguments the verifier does no floating point.
"""
from pathlib import Path
from fractions import Fraction as Q
import sys

HERE = Path(__file__).resolve().parent
C_LO, C_HI = 2/Q(".56147"), 2/Q(".56145")
TESTS = {
    "six": (7, Q(1,8), Q(".03770")),
    "five": (6, Q(1,8), Q(0)),
    "level": (6, Q(".149"), Q(0)),
}
Y = Q(".30")


def require(cond, reason):
    if not cond:
        raise ArithmeticError(reason)


def log_bounds(x):
    # 2 * atanh(t). Tail starts at power 2*N+1 and has ratio at most t^2.
    require(isinstance(x, Q) and x >= 1, x)
    t = (x-1)/(x+1)
    n = 20
    low = 2*sum(t**(2*j+1)/(2*j+1) for j in range(n))
    return low, low + 2*t**(2*n+1)/((2*n+1)*(1-t*t))


def constants(a, lo, hi):
    require(0 <= lo < hi <= a/2 and lo >= a/4 or 0 <= lo < hi <= a/4, (lo, hi))
    f = Q(1) if hi <= a/4 else C_HI*lo/a*log_bounds(a/lo-1)[1]
    g, e = Q(1,2)-2*lo, C_LO*lo
    p = max(hi, a-e)
    w = max(hi, (a-e*g)/(1-e))
    require(hi <= p <= w <= a and g > Y and e < 1, (p, w))
    return f, g, e, p, w


def upper(m, a, lo, hi, r):
    f, g, e, p, w = constants(a, lo, hi)
    require(w <= a < Q(1,m) <= r <= Y, r)
    # A is a lower bound for integral K(t)/t. B is an upper bound for integral K(t).
    A = log_bounds(p/hi)[0]
    B = p-hi
    if p < w:
        early = log_bounds((a-p)/(a-w))
        A += e/a*(log_bounds(w/p)[0]+early[0])
        B += e*early[1]
    late = log_bounds((g-w)/(g-r))
    A += (log_bounds(r/w)[0]+late[0])/g
    B += late[1]
    # Upper affine function of y. Evaluate both endpoints, no sampling of y.
    return max((m*y-1)*f-y*A+B for y in (Q(1,m), Y))


def candidate(m, a, lo, hi):
    # Used only to propose the rational tangent point, never to accept a bound.
    from math import log, exp
    f, g, e, p, w = constants(a, lo, hi)
    d = log(p/hi)
    if p < w:
        d += float(e/a)*log(w*(a-p)/(p*(a-w)))
    y = float(g)/(1+exp(float(g)*(d-m*float(f)))*(g-w)/w)
    return min(Y, max(Q(1,m), Q(round(y*10**8),10**8)))


def generate(m, a, lo, hi, depth=0):
    require(depth < 40, (m, a, lo, hi))
    if lo < a/4 < hi:
        mid = a/4
    else:
        r = candidate(m, a, lo, hi)
        if upper(m, a, lo, hi, r) < 0:
            yield lo, hi, r
            return
        mid = (lo+hi)/2
    yield from generate(m, a, lo, mid, depth+1)
    yield from generate(m, a, mid, hi, depth+1)


def check(name, write):
    m, a, start = TESTS[name]
    path = HERE / (name+".tsv")
    if write:
        data = "".join(f"{lo}\t{hi}\t{r}\n" for lo,hi,r in generate(m,a,start,a/2))
        path.write_bytes(data.encode("ascii"))
    prev, worst = start, Q(-100)
    for idx, line in enumerate(path.read_text("ascii").splitlines(), 1):
        lo, hi, r = map(Q, line.split())
        require(prev == lo, (name, idx, prev, lo))
        bound = upper(m,a,lo,hi,r)
        require(bound < 0, (name, idx, bound))
        worst = max(worst, bound)
        prev = hi
    require(prev == a/2, (name, prev))
    # Round towards +infinity in units of 10^-10 for a readable upper bound.
    print(name, "boxes", idx, "upper bound x 10^10", -((-worst*10**10)//1))


if __name__ == "__main__":
    require(sys.argv[1:] in ([], ["--generate"]), "usage: check.py [--generate]")
    require(log_bounds(Q(3))[1] < Q(4,3), "monotonicity")
    for name in TESTS:
        check(name, "--generate" in sys.argv)
    print("OK")
