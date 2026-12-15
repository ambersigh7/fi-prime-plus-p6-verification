"""Check coverage, counters and every retained triple by integer trial division."""
from pathlib import Path
from hashlib import sha256
from math import isqrt
from functools import lru_cache

FILE = Path(__file__).with_name("scan-2-50000000001.txt")
DIGEST = "72015dcc1726d9110f1973db5f51d9fcbb240851b63a4830df36c55a39ca3304"
BLOCK = 4194304
STOP = 50000000001

def check(ok, message):
    if not ok:
        raise ValueError(message)

def primes_to(n):
    flags = bytearray([1]) * (n+1)
    for i in range(2, isqrt(n)+1):
        if flags[i]:
            flags[i*i::i] = bytes((n-i*i)//i+1)
    return [i for i in range(2, n+1) if flags[i]]

PRIMES = primes_to(isqrt(2*STOP))
@lru_cache(None)
def prime(n):
    if n < 2 or n > 2*STOP:
        return False
    limit = isqrt(n)
    for d in PRIMES:
        if d > limit:
            break
        if n % d == 0:
            return False
    return True

def main():
    raw = FILE.read_bytes()
    check(sha256(raw).hexdigest() == DIGEST, "Unexpected scan data")
    prev = 2
    total = passed = missed = fail = wide = largest = where = 0
    for i, row in enumerate(raw.splitlines(), 1):
        fields = list(map(int, row.split()))
        check(len(fields) == 18, i)
        lo,hi,ok,no,last,far,gap,x,roll = fields[:9]
        check(lo == prev and hi == min((lo//BLOCK+1)*BLOCK, STOP), i)
        check(ok >= 0 and no >= 0 and ok+no <= hi-lo and 0 <= roll < 2**64, i)
        for cnt, value in ((no,last),(hi-lo-ok-no,far)):
            check((not cnt and not value) or
                  (cnt and 2*lo <= value < 2*hi and value % 2 == 0), i)
        check(2*lo <= x < 2*hi and x % 2 == 0 and 0 < gap <= 2**21, i)
        seen, ms, gaps = set(), set(), []
        for j in (9,12,15):
            p,l,m = fields[j:j+3]
            r = x-p
            check(0 < m and p == l*l+m*m and 0 < p < r and p*p > x//2, i)
            check(prime(l) and prime(p) and prime(r), i)
            seen.update((p,l,r))
            ms.add(m)
            gaps.append(r-p)
        check(len(seen) == 9 and len(ms) == 3 and gaps[0] < gaps[1] < gaps[2] == gap, i)
        check((gap*gap > x) <= bool(far), i)
        if gap > largest:
            largest, where = gap, x
        fail,wide = max(fail,last),max(wide,far)
        passed += ok
        missed += no
        total += hi-lo
        prev = hi
    check(prev == STOP and total == STOP-2, "Incomplete scan")
    print("SHA256", DIGEST)
    print("blocks", i, "retained rows checked", 3*i)
    print("even X", total, "three rows", total-missed, "fewer than three", missed)
    print("with gap^2 <= X", passed, "three rows but outside gap bound", total-missed-passed)
    print("last unmatched", fail, "last outside gap bound with three rows", wide)
    print("largest retained gap", largest, "at X", where)
    print("OK")

if __name__ == "__main__":
    main()
