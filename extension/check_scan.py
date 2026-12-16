"""Check the retained rows by trial division. Pass scan files in interval order."""
from functools import lru_cache
from hashlib import sha256
from math import isqrt
from pathlib import Path
import sys

BLOCK = 1 << 22
PAD = 1 << 20


def require(test, where):
    if not test:
        raise ValueError(where)


def prime_table(top):
    flags = bytearray([1]) * (top + 1)
    flags[:2] = b"\0\0"
    for i in range(2, isqrt(top) + 1):
        if flags[i]:
            flags[i*i::i] = bytes((top-i*i)//i + 1)
    return [i for i in range(2, top + 1) if flags[i]]


PRIMES = prime_table(1_000_000)


@lru_cache(150000)
def prime(x):
    require(x <= 10**12, x)
    if x < 2:
        return False
    bound = isqrt(x)
    for p in PRIMES:
        if p > bound:
            return True
        if x % p == 0:
            return False
    return True


def check_file(path, expected_start=None):
    name, a, b = path.stem.split("-")
    start, stop = int(a), int(b)
    require(name == "scan" and 2 <= start < stop <= 999983222784, path.name)
    require(expected_start is None or start == expected_start, path.name)
    prev = start
    count = passed = missed = last_fail = last_far = max_gap = argmax = 0
    raw = path.read_bytes()
    require(raw.endswith(b"\n"), path.name)
    for idx, line in enumerate(raw.splitlines(), 1):
        values = list(map(int, line.split()))
        loc = (path.name, idx)
        require(len(values) == 18, loc)
        lo, hi, short, fail, xfail, xfar, gap, x, roll = values[:9]
        require(lo == prev and hi == min((lo//BLOCK+1)*BLOCK, stop), loc)
        require(0 <= short <= hi-lo and 0 <= fail <= hi-lo-short, loc)
        require(0 <= roll < 2**64 and 0 < gap <= 2*PAD and x % 2 == 0, loc)
        require(2*lo <= x < 2*hi, loc)
        for n, last in ((fail, xfail), (hi-lo-short-fail, xfar)):
            require((not n and not last) or (n and 2*(lo+n-1) <= last < 2*hi and not last%2), loc)
        seen, coords, gaps = set(), set(), []
        for i in (9, 12, 15):
            p, ell, m = values[i:i+3]
            r = x-p
            require(0 < m and 0 < ell and p == ell**2+m**2 and 0 < p < r, loc)
            require(p*p > x//2 and prime(ell) and prime(p) and prime(r), loc)
            seen.update((p, ell, r))
            coords.add(m)
            gaps.append(r-p)
        require(len(seen) == 9 and len(coords) == 3 and gaps[0] < gaps[1] < gaps[2] == gap, loc)
        require(gap**2 <= x or xfar >= x, loc)
        require(not xfar or gap**2 > xfar, loc)
        count += hi-lo
        passed += short
        missed += fail
        last_fail = max(last_fail, xfail)
        last_far = max(last_far, xfar)
        if gap > max_gap:
            max_gap, argmax = gap, x
        prev = hi
    require(prev == stop and count == stop-start, path.name)
    return (start, stop, idx, count, passed, missed, last_fail, last_far, max_gap, argmax,
            sha256(raw).hexdigest())


def main(paths):
    require(paths, "Pass scan files in interval order")
    prev = None
    print("start stop blocks count short missed last_fail last_far max_gap argmax sha256")
    for path in paths:
        row = check_file(Path(path), prev)
        prev = row[1]
        print(*row, flush=True)
    print("OK")


if __name__ == "__main__":
    main(sys.argv[1:])
