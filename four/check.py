"""Compare all first-three fields with the reference scan, and check fourth-row records."""
import hashlib
from pathlib import Path
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"extension"))
from check_scan import BLOCK, PAD, prime, require


def check(four, reference, expected):
    raw = four.read_bytes()
    data = raw.splitlines()
    ref = reference.read_bytes().splitlines()
    require(len(data)==len(ref) and raw.endswith(b"\n"), four)
    start,stop=map(int,four.stem.split("-")[1:])
    require(start == expected, (four, expected))
    prev = start
    short = missed = last_fail = far = worst = arg = 0
    for i,(line, baseline) in enumerate(zip(data,ref),1):
        v = list(map(int,line.split()))
        w = list(map(int,baseline.split()))
        loc = four.name,i
        require(len(v)==28 and len(w)==18 and v[:9]==w[:9], (loc,v[:9],w[:9]))
        lo,hi = v[:2]
        require(prev==lo and hi==min((lo//BLOCK+1)*BLOCK,stop), loc)
        ok,no,xfail,xfar,gap,x,hash4 = v[9:16]
        require(0<=ok<=v[2] and v[3]<=no and ok+no<=hi-lo and 0<=hash4<2**64, loc)
        for cnt,end in [(no,xfail),(hi-lo-no-ok,xfar)]:
            require((cnt==0 and end==0) or (cnt>0 and 2*(lo+cnt-1)<=end<2*hi and end%2==0), loc)
        require(2*lo<=x<2*hi and x%2==0 and 0<gap<=2*PAD,loc)
        require(gap**2<=x or xfar>=x,loc)
        require(xfar==0 or gap**2>xfar,loc)
        coords, seen, gaps = set(),set(),[]
        for j in (16,19,22,25):
            p,l,m = v[j:j+3]
            r=x-p
            require(0<m and 0<l and p==l*l+m*m and p*p>x//2 and p<r,loc)
            require(prime(p) and prime(l) and prime(r),loc)
            coords.add(m)
            seen.update((p,l,r))
            gaps.append(r-p)
        require(len(coords)==4 and len(seen)==12 and gaps[0]<gaps[1]<gaps[2]<gaps[3]==gap, loc)
        if gap>worst:
            worst,arg = gap,x
        prev=hi
        short+=ok
        missed+=no
        last_fail=max(last_fail,xfail)
        far=max(far,xfar)
    require(prev==stop, four)
    return (start,stop,len(data),stop-start,short,missed,last_fail,far,worst,arg,
            hashlib.sha256(raw).hexdigest())


def main(files):
    prev = 2
    for path in files:
        p=Path(path)
        a,b=map(int,p.stem.split("-")[1:])
        ref=HERE.parent/("computation" if a==2 else "extension/blocks")/f"scan-{a}-{b}.txt"
        result=check(p,ref,prev)
        print(*result,flush=True)
        prev=b


if __name__=="__main__":
    paths = sys.argv[1:] or sorted((HERE/"blocks").glob("four-*.txt"),
                                  key=lambda p:int(p.stem.split("-")[1]))
    require(paths,"No data")
    main(paths)
