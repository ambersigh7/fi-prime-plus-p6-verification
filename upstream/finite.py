"""Independent bounded check of the README predicate, using integer arithmetic."""
from math import isqrt, prod
from collections import Counter
from hashlib import sha256
from struct import pack

M = 1_000_000
spf = list(range(M+1))
for k in range(2, isqrt(M)+1):
    if spf[k] == k:
        for j in range(k*k,M+1,k):
            if spf[j] == j:
                spf[j] = k

fi = {}
for ell in range(2,isqrt(M)+1):
    if spf[ell]!=ell:
        continue
    for m in range(isqrt(M-ell**2)+1):
        p = ell**2 + m**2
        if spf[p]==p:
            fi.setdefault(p,(ell,m))
primes=sorted(fi)
missing=[]
counts=Counter()
digest=sha256()
for x in range(2,M+1,2):
    for p in primes:
        if p>=x:
            break
        r=x-p
        factors=[]
        a=r
        while a>1:
            q=spf[a]
            if q**56<x or q in factors or len(factors)==6:
                break
            factors.append(q)
            a//=q
        if a!=1:
            continue
        ell,m=fi[p]
        assert p%4==1 and p==ell**2+m**2 and p+prod(factors)==x
        assert len(set(factors))==len(factors)<=6 and all(spf[q]==q and q**56>=x for q in factors)
        counts[len(factors)]+=1
        digest.update(pack('<5I',x,p,ell,m,r))
        break
    else:
        missing.append(x)
        continue
    if p>=x:
        missing.append(x)
print('FI primes',len(fi),'missing',missing,'counts',sorted(counts.items()),'SHA256',digest.hexdigest())
assert sum(counts.values())+len(missing)==M//2
