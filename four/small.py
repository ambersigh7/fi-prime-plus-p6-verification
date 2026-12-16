"""Exhaustive finite search below both switches from failure to success."""
from pathlib import Path
from math import isqrt
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"extension"))
from check_scan import prime_table, require


def maximum(rows, used_l=frozenset(), used_m=frozenset(), used_p=frozenset(), start=0):
    size=len(used_l)
    if size==4:
        return 4
    best=size
    for i in range(start,len(rows)):
        p,l,m=rows[i]
        if p in used_p or l in used_l or m in used_m:
            continue
        best=max(best,maximum(rows,used_l|{l},used_m|{m},used_p|{p},i+1))
        if best==4:
            break
    return best


def main():
    primes=set(prime_table(8200))
    fi=[(l*l+m*m,l,m) for l in sorted(primes) if l*l<4100
        for m in range(1,1+isqrt(4100-l*l)) if l*l+m*m in primes]
    misses={3:[],4:[]}
    samples={}
    for n in range(2,4101):
        rows=[(p,l,m) for p,l,m in fi if p<n and p*p>n and 2*n-p in primes]
        # Every prime coordinate is < sqrt(n), all p are in (sqrt(n),n), and all r > n.
        cap=maximum(rows)
        for k in (3,4):
            if cap<k:
                misses[k].append(2*n)
                samples[k]=(cap,rows)
    for k in (3,4):
        print("requested", k, "misses",len(misses[k]),"last",max(misses[k]))
        print("last miss: cap and (p,l,m) candidates",samples[k])
        print(*misses[k])
        require(max(misses[k]) <= {3:4598,4:8198}[k],k)


if __name__=="__main__":
    main()
