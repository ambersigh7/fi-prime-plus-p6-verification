"""Exhaustively list all left FI witnesses at the two reported extremal inputs."""
from itertools import combinations
from math import isqrt
import sys
from check_scan import prime, PRIMES, require


def witnesses(x, max_gap):
    require(x % 2 == 0 and 0 < max_gap < x, (x, max_gap))
    hi = x//2 - 1
    lo = (x-max_gap+1)//2
    require(lo**2 > x//2, "range outside the large-X test")
    rows = []
    for ell in PRIMES:
        base = ell**2
        if base > hi:
            break
        # Include m = 0, which cannot give a prime p.
        low_m = isqrt(lo-base-1)+1 if lo > base else 0
        high_m = isqrt(hi-base)
        for m in range(low_m, high_m+1):
            p = base + m*m
            r = x-p
            if p % 2 and not any((p > d and p % d == 0) or (r > d and r % d == 0)
                                 for d in PRIMES[1:100]) and prime(p) and prime(r):
                rows.append((r-p, p, ell, m, r))
    return sorted(rows)


def possible(rows):
    return any(len({r[3] for r in batch}) == 3 and
               len({r[i] for r in batch for i in (1, 2, 4)}) == 9
               for batch in combinations(rows, 3))


def main(last, x, gap):
    for value, bound in ((last, isqrt(last)), (x, gap)):
        data = witnesses(value, bound)
        print("X", value, "max gap", bound, "rows", len(data))
        print("gap p ell m r")
        for row in data:
            print(*row)
        print("admissible triple", possible(data))
        if value == last and bound == isqrt(last):
            require(not possible(data), "the last greedy miss is avoidable")
        else:
            require(possible(data), "reported triple is missing")
            require(not possible([r for r in data if r[0] < gap]), "a closer triple exists")
    print("OK")


if __name__ == "__main__":
    main(*map(int, sys.argv[1:]))
