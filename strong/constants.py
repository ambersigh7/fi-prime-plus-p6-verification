"""Cross-check the scalar inequalities in Rough239 with exact rational arithmetic."""
from fractions import Fraction as Q
from math import factorial


def check(ok, key):
    if not ok:
        raise ArithmeticError(key)


def lower(ratio, value, n=9):
    x = (ratio-1)/(ratio+1)
    check(0 <= x < 1, ratio)
    check(value <= 2*sum(x**(2*j+1)/(2*j+1) for j in range(n)), ratio)
    return value


def upper(ratio, value, n):
    check(ratio > 0 and value > 0 and ratio < sum(value**j/factorial(j) for j in range(n)), ratio)
    return value


z, w, y = Q(9,239), Q(".0786"), Q(".272")
a, g, e, h = Q(1,8), Q(".42467"), Q(".134149"), Q("1.00030")
check(Q(".49999")-2*z > g, "late denominator")
check(Q("3.5623") >= 2/Q(".56145"), "sieve coefficient")
check(Q("3.5623")*z + Q(".00002")*Q(".1") <= e, "early kernel")
s = a/z
f = (2/Q(".56147"))*lower(s-1, Q(".841327"))/s
check(f >= Q(".90282"), "linear lower estimate")
check(Q(".90282")-Q(".00001") >= Q(".90280"), "level perturbation")
check(Q(".90280")-Q(".00001")-Q(".00002") >= Q(".90276"), "early errors")
i = e/a*upper(w/z, Q(".735856"), 11) + (e/a-e/y)*upper((a-z)/(a-w), Q(".632545"), 11)
j = h/g*upper(y/w, Q("1.241431"), 13) + (h/g-h/y)*lower((g-w)/(g-y), Q(".818362"))
check(i < Q("1.156590") and j < Q("1.84221"), "kernel integrals")
check(Q("1.156590")*Q("1.00001") <= Q("1.156603"), "first prime sum")
check(Q("1.84221")*Q("1.00001") <= Q("1.84223"), "second prime sum")
check(Q("1.156603")+Q(".00002") <= Q("1.15663"), "early bound")
check(Q("1.84223")+Q(".00004")+Q(".00001") <= Q("1.84229"), "late bound")
check(7-Q("1.00001")/y >= Q("3.3234"), "Richert coefficient")
margin = Q(".90276")-Q(".00005")-(Q("1.15663")+Q("1.84229"))/Q("3.3234")
check(margin > Q(".00030"), "winners")
check(Q(3,80) < Q(5,133) < z, "packing")
print("z", z, "gain", z-Q(3,80), "packing", Q(5,133))
print("early integral <", Q("1.156590"), "late integral <", Q("1.84221"))
print("margin", margin, "certified", Q(".00030"))
print("OK")
