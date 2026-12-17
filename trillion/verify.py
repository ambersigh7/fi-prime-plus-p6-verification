"""Cross-check the two extended scans and the retained prime coordinates."""
from pathlib import Path
import argparse
import hashlib
import sys
from run import segments,STEP

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"four"))
from check import check
from check_scan import check_file,require


def verify(dst,a,b,quick):
    three=dst/f"scan-{a}-{b}.txt"
    four=dst/f"four-{a}-{b}.txt"
    if quick:
        def totals(path,start):
            raw=path.read_bytes()
            rows=raw.splitlines()
            offset=2 if start==3 else 9
            summary=[a,b,len(rows),b-a,0,0,0,0,0,0]
            base=[]
            pos=a
            for row in rows:
                v=list(map(int,row.split()))
                require(len(v)==(18 if start==3 else 28),row)
                require(v[:2]==[pos,min((pos//STEP+1)*STEP,b)],row)
                pos=v[1]
                base.append(v[:9])
                short,no,fail,far,gap,x,digest=v[offset:offset+7]
                require(0<=short<=v[1]-v[0] and 0<=digest<2**64,v)
                require(0<gap and 2*v[0]<=x<2*v[1] and x%2==0,v)
                summary[4]+=short
                summary[5]+=no
                summary[6]=max(summary[6],fail)
                summary[7]=max(summary[7],far)
                if gap>summary[8]:
                    summary[8:10]=gap,x
            require(pos==b,pos)
            return (*summary,hashlib.sha256(raw).hexdigest()),base
        r,t=totals(three,3)
        s,u=totals(four,4)
        require(t==u,a)
    else:
        r=check_file(three,a)
        s=check(four,three,a)
    for v in r,s:
        require(v[:2]==(a,b) and v[4:8]==(b-a,0,0,0),v)
    return r,s


def main(dst,quick):
    count=0
    best=[(0,0),(0,0)]
    for a,b in segments():
        r,s=verify(dst,a,b,quick)
        count+=r[2]
        for i,v in enumerate((r,s)):
            print(i+3,*v,flush=True)
            best[i]=max(best[i],(v[8],-v[9]))
    print("blocks",count,"maxima",*((g,-x) for g,x in best))
    print("OK")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--quick",action="store_true",help="Skip trial division")
    p.add_argument("--dir",type=Path,default=HERE/"blocks")
    args=p.parse_args()
    main(args.dir,args.quick)
