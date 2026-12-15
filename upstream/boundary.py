"""Check two candidate representations at the first even integer above 3**56."""
from math import isqrt, prod

X = 3**56 + 1

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))

def check(l, m, S):
    p = l*l + m*m
    assert X % 2 == 0 and prime(l) and prime(p)
    assert p + prod(S) == X
    assert len(S) == len(set(S)) == 6 and all(map(prime,S))
    rejected = [q for q in S if q**56 < X]
    print(X, p, l, m, S, 'excluded primes:', rejected)
    return rejected

assert check(19,64,[5,283,1033,39023,67448677,136031477]) == []
assert check(83,18,[3,7,15551,185099,226945241,38149381]) == [3]
