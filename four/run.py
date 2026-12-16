"""Run the independent scanner on disjoint, block-aligned portions of one interval."""
import concurrent.futures
import hashlib
from pathlib import Path
import subprocess
import sys
import time

BLOCK = 1 << 22
HERE = Path(__file__).resolve().parent


def scan(exe, start, stop, workers, destination):
    now = time.monotonic()
    if not 2 <= start < stop <= 500000000001 or not 1 <= workers <= 6:
        raise ValueError((start,stop,workers))
    bounds = [start]
    for j in range(1,workers):
        point = (start+(stop-start)*j//workers)//BLOCK*BLOCK
        if bounds[-1] < point < stop:
            bounds.append(point)
    bounds.append(stop)

    def part(lo,hi):
        return subprocess.check_output([str(exe),str(lo),str(hi)]).replace(b"\r\n",b"\n")

    with concurrent.futures.ThreadPoolExecutor(workers) as pool:
        data = b"".join(pool.map(part,bounds,bounds[1:]))
    prev = start
    for line in data.splitlines():
        fields = [int(x) for x in line.split()]
        if len(fields)!=28 or fields[0]!=prev or fields[1]!=min((prev//BLOCK+1)*BLOCK,stop):
            raise ValueError(line)
        prev = fields[1]
    if prev!=stop:
        raise ValueError(prev)
    with destination.open("xb") as out:
        out.write(data)
    print(start, stop, len(data.splitlines()), round(time.monotonic()-now,1),
          hashlib.sha256(data).hexdigest(), flush=True)


if __name__=="__main__":
    binary = Path(sys.argv[1]).resolve()
    start, stop, jobs = map(int,sys.argv[2:5])
    scan(binary,start,stop,jobs,Path(f"four-{start}-{stop}.txt"))
