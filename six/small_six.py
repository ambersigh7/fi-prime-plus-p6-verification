"""Exhaustive finite search below both switches from failure to success."""
from pathlib import Path
from math import isqrt
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"extension"))
from check_scan import prime_table, require


def maximum(rows, used_l=frozenset(), used_m=frozenset(), used_p=frozenset(), start=0):
    size=len(used_l)
    if size==6:
        return 6
    best=size
    for i in range(start,len(rows)):
        p,l,m=rows[i]
        if p in used_p or l in used_l or m in used_m:
            continue
        best=max(best,maximum(rows,used_l|{l},used_m|{m},used_p|{p},i+1))
        if best==6:
            break
    return best


def main():
    primes=set(prime_table(14470))
    fi=[(l*l+m*m,l,m) for l in sorted(primes) if l*l<7235
        for m in range(1,1+isqrt(7235-l*l)) if l*l+m*m in primes]
    misses={5:[],6:[]}
    samples={}
    for n in range(2,7236):
        rows=[(p,l,m) for p,l,m in fi if p<n and p*p>n and 2*n-p in primes]
        # Every prime coordinate is < sqrt(n), all p are in (sqrt(n),n), and all r > n.
        cap=maximum(rows)
        for k in (5,6):
            if cap<k:
                misses[k].append(2*n)
                samples[k]=(cap,rows)
    for k in (5,6):
        print("requested", k, "misses",len(misses[k]),"last",max(misses[k]))
        print("last miss: cap and (p,l,m) candidates",samples[k])
        print(*misses[k])
        require(max(misses[k]) <= {5:9938,6:14468}[k],k)


if __name__=="__main__":
    main()
