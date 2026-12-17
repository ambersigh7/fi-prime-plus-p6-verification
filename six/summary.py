"""Check contiguous coverage, all four-row fields, and summarize the two extra quotas."""
from run_six import HERE,parts,portions,STEP
from pathlib import Path
import hashlib,sys
from math import isqrt
from itertools import combinations
sys.path.insert(0,str(HERE.parent/"extension"))
from check_scan import require
from extremes import witnesses

def main():
    digest=iter((HERE/"runs.log").read_text().splitlines()[1:])
    chunks=iter(portions())
    count=0
    prev=2
    best=[(0,0)]*3
    last=[0]*3
    outside=[0]*3
    misses=[0]*3
    for a,b in parts():
        require(a==prev,a)
        ref=HERE.parent/("four" if a<331000000001 else "trillion")/"blocks"/f"four-{a}-{b}.txt"
        path=HERE/"blocks"/f"six-{a}-{b}.txt"
        rows=path.read_bytes().splitlines()
        refrows=ref.read_bytes().splitlines()
        require(len(rows)==len(refrows),path)
        used=0
        while used<len(rows):
            x,y=next(chunks)
            u,v,n,secs,sha=next(digest).split()
            group=rows[used:used+int(n)]
            require((x,y)==(int(u),int(v))==(int(group[0].split()[0]),int(group[-1].split()[1])),x)
            require(hashlib.sha256(b"\n".join(group)+b"\n").hexdigest()==sha,x)
            used+=int(n)
        for s,t in zip(rows,refrows):
            v=list(map(int,s.split()))
            r=list(map(int,t.split()))
            lo,hi=v[:2]
            require(len(v)==56 and v[:9]==r[:2]+r[9:16],lo)
            require(lo==prev and hi==min((lo//STEP+1)*STEP,b),lo)
            prev=hi
            count+=1
            short=hi-lo
            no=0
            for i in range(3):
                start=2+7*i
                ok,fail,end,far,d,x,h=v[start:start+7]
                require(0<=ok<=short and no<=fail<=hi-lo-ok and 0<=h<2**64,lo)
                require(2*lo<=x<2*hi and x%2==0 and 0<d<=2**21,x)
                for num,z in [(fail,end),(hi-lo-ok-fail,far)]:
                    require((num==0 and z==0) or (num>0 and 2*(lo+num-1)<=z<2*hi and z%2==0),lo)
                require(d*d<=x or far>=x,x)
                require(not far or d*d>far,far)
                short,no=ok,fail
                best[i]=max(best[i],(d,-x))
                last[i]=max(last[i],end)
                outside[i]=max(outside[i],far)
                misses[i]+=fail
        require(prev==b,b)
    require(next(digest,None)==next(chunks,None)==None and prev==500000000001,prev)
    print("blocks",count,"even inputs",prev-2,"last even",2*prev-2)
    for i,(gap,negx) in enumerate(best):
        print("quota",i+4,"greedy misses",misses[i],"last",last[i],"last wide",outside[i],
              "max gap",gap,"first at",-negx)
    print("OK")

if __name__=="__main__":
    main()
