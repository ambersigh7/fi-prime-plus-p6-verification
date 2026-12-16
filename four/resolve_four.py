"""Classify short-window greedy misses for four rows by exhaustive enumeration.
Run the executable on truncated prefixes only when a block has several misses.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
import math
import subprocess
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"extension"))
from check_scan import require, BLOCK
from extremes import witnesses


def size4(rows):
    for k in range(4,0,-1):
        for chosen in combinations(rows,k):
            if len({r[3] for r in chosen})==k and len({r[j] for r in chosen
                                                       for j in (1,2,4)})==3*k:
                return k
    return 0


def locate(exe, item):
    lo,hi,cnt,last=item
    points=[]
    while cnt:
        require(2*lo<=last<2*hi and last%2==0,(lo,hi,last))
        points.append(last)
        cnt-=1
        if cnt:
            hi=last//2
            v=list(map(int,subprocess.check_output([str(exe),str(lo),str(hi)]).split()))
            require(len(v)==28 and (v[0],v[1],v[10])==(lo,hi,0), v)
            require(hi-lo-v[9]==cnt, v)
            last=v[12]
    return points[::-1]


def blocks(paths):
    prev=50000000001
    for p in paths:
        a,b=map(int,p.stem.split("-")[1:])
        require(a==prev,p.name)
        for line in p.read_bytes().splitlines():
            v=list(map(int,line.split()))
            lo,hi=v[:2]
            require(len(v)==28 and lo==prev and hi==min((lo//BLOCK+1)*BLOCK,b),line)
            require(0<=v[9]<=hi-lo and v[10]==0,line)
            if hi-lo-v[9]:
                yield lo,hi,hi-lo-v[9],v[12]
            prev=hi
        require(prev==b,p.name)


def run(exe,paths,target):
    with target.open("x",encoding="ascii",buffering=1,newline="\n") as out:
        with ThreadPoolExecutor(4) as pool:
            for group in pool.map(lambda item:locate(exe,item), blocks(paths)):
                for x in group:
                    rows=witnesses(x,math.isqrt(x))
                    print(x,size4(rows),len(rows),*(v for row in rows for v in row),file=out)


def verify(paths,record,full=False):
    from collections import Counter
    hist=Counter()
    last=[0]*4
    it=iter(record.read_bytes().splitlines())
    for lo,hi,total,end in blocks(paths):
        previous=2*lo-1
        for _ in range(total):
            v=list(map(int,next(it).split()))
            x,k,n=v[:3]
            require(len(v)==3+5*n and x%2==0 and previous<x<2*hi,x)
            rows=[tuple(v[i:i+5]) for i in range(3,len(v),5)]
            require(k==size4(rows),x)
            if full:
                require(rows==witnesses(x,math.isqrt(x)),x)
            hist[k,n]+=1
            for i in range(k,4):
                last[i]=x
            previous=x
        require(previous==end,(lo,end))
    require(next(it,None) is None,"extra records")
    print("greedy misses",sum(hist.values()),"rescued",sum(v for (k,n),v in hist.items() if k==4))
    for (k,n),v in sorted(hist.items()):
        print("capacity",k,"candidates",n,"count",v)
    print("last misses for quotas 1 to 4",*last)
    return last


def check_extremes(last,x,gap):
    for t,bound in ((last,math.isqrt(last)),(x,gap)):
        rows=witnesses(t,bound)
        print("X",t,"gap bound",bound,"capacity capped at 4",size4(rows))
        print("gap p ell m r")
        for r in rows:
            print(*r)
        if t==last and bound==math.isqrt(last):
            require(size4(rows)<4,t)
        else:
            require(size4(rows)==4 and size4([r for r in rows if r[0]<gap])<4,t)
    print("OK")


if __name__=="__main__":
    ps=sorted((HERE/"blocks").glob("four-*.txt"),key=lambda p:int(p.stem.split("-")[1]))
    require(int(ps[0].stem.split("-")[1])==2,"Missing initial interval")
    if len(sys.argv)==3:
        run(Path(sys.argv[1]).resolve(),ps[1:],Path(sys.argv[2]))
    else:
        last=verify(ps[1:],HERE/"exceptions.txt","--full" in sys.argv)
        data=[list(map(int,s.split()[:10])) for s in (HERE/"checked.log").read_bytes().splitlines()]
        gap,arg=max((v[8],-v[9]) for v in data)
        check_extremes(last[-1],-arg,gap)
