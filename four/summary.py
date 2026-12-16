"""Verify integrity and compare all recorded first-three counts and hashes."""
from pathlib import Path
from hashlib import sha256
from resolve_four import verify,check_extremes,require,HERE
from check_scan import BLOCK
import sys


def main(full):
    files=[]
    prev=2
    fail=last=wide=gap=where=short=count=nblock=0
    for line in (HERE/"checked.log").read_text().splitlines():
        record=line.split()
        a,b,n,span,ok,no,end,out,dist,arg=map(int,record[:10])
        require(prev==a and b-a==span,line)
        f=HERE/"blocks"/f"four-{a}-{b}.txt"
        ref=HERE.parent/("computation" if a==2 else "extension/blocks")/f"scan-{a}-{b}.txt"
        files.append(f)
        raw=f.read_bytes()
        require(sha256(raw).hexdigest()==record[-1], f)
        rows=raw.splitlines()
        earlier=ref.read_bytes().splitlines()
        require(len(rows)==len(earlier)==n, f)
        ps=pn=pl=pw=pg=px=0
        for i,(s,t) in enumerate(zip(rows,earlier)):
            v=list(map(int,s.split()))
            w=list(map(int,t.split()))
            require(len(v)==28 and v[:9]==w[:9], (f,i))
            require(v[0]==prev and v[1]==min((prev//BLOCK+1)*BLOCK,b),(f,i))
            ps+=v[9]
            pn+=v[10]
            pl=max(pl,v[11])
            pw=max(pw,v[12])
            if v[13]>pg:
                pg,px=v[13:15]
            prev=v[1]
        require((ps,pn,pl,pw,pg,px)==(ok,no,end,out,dist,arg),line)
        require(prev==b,f)
        count+=span
        nblock+=n
        short+=ok
        fail+=no
        last=max(last,end)
        wide=max(wide,out)
        if dist>gap:
            gap,where=dist,arg
    require(count==prev-2 and last==8198, count)
    print("inclusive X",4,2*(prev-1),"even cases",count)
    print("matching blocks",nblock,"checked peak rows",4*nblock)
    print("greedy four successes",count-fail,"greedy misses",fail,"last miss",last)
    print("short successes",short,"last greedy outside bound",wide)
    print("largest fourth gap",gap,"first at",where)
    limits=verify(files[1:],HERE/"exceptions.txt",full)
    check_extremes(limits[-1],where,gap)


if __name__=="__main__":
    main("--full" in sys.argv)
