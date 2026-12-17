"""Reproduce the six-row search. Each chunk consists of whole reference blocks."""
import argparse
import hashlib
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
STEP = 1 << 22


def parts():
    for line in (HERE.parent / "four/checked.log").read_text().splitlines():
        yield tuple(map(int,line.split()[:2]))
    for a in range(331000000001,500000000001,13000000000):
        yield a,a+13000000000


def portions():
    for a,b in parts():
        while a < b:
            c = min(b,(a//STEP+119)*STEP)
            yield a,c
            a = c


def scan(binary, dest, jobs, first, end, control):
    print("six",hashlib.sha256(binary.read_bytes()).hexdigest(),flush=True)
    dest.mkdir(exist_ok=True)
    def run(pair):
        a,b = pair
        target = dest/f"six-{a}-{b}.txt"
        if target.exists():
            raise FileExistsError(target)
        start = time.monotonic()
        data = subprocess.check_output([str(binary),str(a),str(b)]).replace(b"\r\n",b"\n")
        prev = a
        for row in data.splitlines():
            v = list(map(int,row.split()))
            if len(v)!=56 or v[:2]!=[prev,min((prev//STEP+1)*STEP,b)]:
                raise ValueError(row)
            prev=v[1]
        if prev!=b:
            raise ValueError(prev)
        with target.open("xb") as out:
            out.write(data)
        return a,b,len(data.splitlines()),round(time.monotonic()-start,1),hashlib.sha256(data).hexdigest()
    pairs = [(a,b) for a,b in portions() if first<=a and b<=end]
    if not pairs or pairs[0][0]!=first or pairs[-1][1]!=end:
        raise ValueError("Endpoints must be chunk boundaries")
    i=0
    while i<len(pairs):
        n=int(control.read_text().strip()) if control else jobs
        if not 1<=n<=10:
            raise ValueError(n)
        with ThreadPoolExecutor(n) as pool:
            for result in pool.map(run,pairs[i:i+n]):
                print(*result,flush=True)
        i+=n


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("binary",type=Path)
    p.add_argument("destination",type=Path)
    p.add_argument("--jobs",type=int,default=4)
    p.add_argument("--first",type=int,default=2)
    p.add_argument("--end",type=int,default=500000000001)
    p.add_argument("--control",type=Path,help="Optional file containing a worker count from 1 to 10")
    args=p.parse_args()
    scan(args.binary.resolve(),args.destination,args.jobs,args.first,args.end,args.control)
