"""Locate every greedy miss in the extension and classify it exhaustively."""
from hashlib import sha256
from itertools import combinations
from math import isqrt
from pathlib import Path
from subprocess import check_output
import sys
from check_scan import require, BLOCK
from extremes import witnesses


def misses(exe, lo, hi, count, last):
    """Recover additional misses from shorter prefixes of the same block."""
    while count:
        require(2*lo <= last < 2*hi and last % 2 == 0, last)
        yield last
        count -= 1
        if not count:
            return
        hi = last//2
        v = list(map(int, check_output([str(exe), str(lo), str(hi)]).split()))
        require(len(v) == 18 and (v[0], v[1], v[3]) == (lo, hi, 0), v)
        require(hi-lo-v[2] == count, v)
        last = v[5]


def find(exe, path):
    _, start, stop = path.stem.split("-")
    prev, stop = int(start), int(stop)
    require(prev >= 50000000001, path)
    for line in path.read_bytes().splitlines():
        v = list(map(int, line.split()))
        lo, hi, short, failed, _, last = v[:6]
        require(lo == prev and hi == min((lo//BLOCK+1)*BLOCK, stop), line)
        require(failed == 0 and 0 <= short <= hi-lo, line)
        yield from sorted(misses(exe, lo, hi, hi-lo-short, last))
        prev = hi
    require(prev == stop, path)


def size(rows):
    for n in range(3, 0, -1):
        for group in combinations(rows, n):
            if len({r[3] for r in group}) == n and len({r[i] for r in group
                                                        for i in (1, 2, 4)}) == 3*n:
                return n
    return 0


def run(exe, path, target):
    with target.open("x", encoding="ascii", buffering=1, newline="\n") as out:
        print("#", path.name, sha256(path.read_bytes()).hexdigest(), file=out)
        n = 0
        for x in find(exe, path):
            rows = witnesses(x, isqrt(x))
            print(x, size(rows), len(rows), *(v for r in rows for v in r), file=out)
            n += 1
        print("# checked", n, file=out)


if __name__ == "__main__":
    run(Path(sys.argv[1]).resolve(), Path(sys.argv[2]), Path(sys.argv[3]))
