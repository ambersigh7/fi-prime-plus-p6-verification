"""Summarize the extension, cross-check block locations and optionally recompute."""
from collections import Counter
from hashlib import sha256
from math import isqrt
from pathlib import Path
import argparse
from check_scan import check_file, require
from extremes import witnesses
from resolve import size

HERE = Path(__file__).resolve().parent


def summarize(full=False):
    prev = 50000000001
    blocks = total = short = fail = max_gap = where = 0
    hist = Counter()
    last = [0] * 3
    failures = []
    for line in (HERE/"verified.log").read_text("ascii").splitlines()[1:]:
        v = line.split()
        row = (*map(int,v[:-1]), v[-1])
        a,b,num,count,ok,bad,last_bad,last_out,gap,x,digest = row
        require(a == prev and b > a and b-a == count and not bad and not last_bad, row)
        scan = HERE/"blocks"/f"scan-{a}-{b}.txt"
        data = scan.read_bytes()
        require(sha256(data).hexdigest() == digest, scan)
        if full:
            require(check_file(scan,a) == row, row)
        exc = (HERE/"exceptions"/f"exceptions-{a}-{b}.txt").read_text("ascii").splitlines()
        require(exc[0] == f"# {scan.name} {digest}", scan)
        require(exc[-1] == f"# checked {count-ok}" and len(exc) == count-ok+2, scan)
        rec = [list(map(int, s.split())) for s in exc[1:-1]]
        require(all(u[0] < w[0] for u,w in zip(rec,rec[1:])), a)
        require((rec[-1][0] if rec else 0) == last_out, a)
        used, top, arg, end = 0, 0, 0, a
        for segment in data.splitlines():
            lo,hi,near,miss,_,far,dist,z = map(int,segment.split()[:8])
            require(lo == end and lo < hi and not miss and 0 <= near <= hi-lo, lo)
            group = rec[used:used+hi-lo-near]
            require(len(group) == hi-lo-near and (group[-1][0] if group else 0) == far, lo)
            for point in group:
                X, cap, num_rows = point[:3]
                require(X % 2 == 0 and 2*lo <= X < 2*hi and len(point) == 3+5*num_rows, X)
                rows = [tuple(point[j:j+5]) for j in range(3,len(point),5)]
                require(size(rows) == cap, X)
                if full:
                    require(witnesses(X,isqrt(X)) == rows, X)
                hist[cap,num_rows] += 1
                for k in (1,2,3):
                    if cap < k:
                        last[k-1] = X
                if cap < 3:
                    failures.append(X)
            used += len(group)
            if dist > top:
                top,arg = dist,z
            end = hi
        require((top,arg,end,used,len(data.splitlines())) == (gap,x,b,count-ok,num), a)
        if gap > max_gap:
            max_gap, where = gap,x
        prev = b
        blocks += num
        total += count
        short += ok
        fail += bad
    require(total and total==prev-50000000001 and sum(hist.values())==total-short, total)
    print("inclusive even X", 100000000002, 2*(prev-1))
    print("blocks", blocks, "retained triples", blocks, "retained rows", 3*blocks)
    print("checked",total,"three rows",total-fail,"greedy short", short)
    print("greedy outside sqrt", total-short,"true outside sqrt",len(failures))
    print("capacity (capped at 3), number of rows, count at greedy misses")
    for key in sorted(hist):
        print(*key,hist[key])
    for k,point in enumerate(last,1):
        print("last X with fewer than",k,"short rows",point)
    print("max gap and first X",max_gap,where)
    print("OK")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="Recheck all retained rows and exceptions")
    summarize(parser.parse_args().full)
