"""Run either of the two published scanners on the remaining 169 billion inputs."""
from pathlib import Path
import argparse
import concurrent.futures
import hashlib
import subprocess
import time

START, STOP, PART, STEP = 331000000001, 500000000001, 13000000000, 1 << 22


def segments():
    for lo in range(START, STOP, PART):
        yield lo, min(lo + PART, STOP)


def produce(exe, kind, jobs, dst, first):
    print(kind, hashlib.sha256(exe.read_bytes()).hexdigest(), jobs, flush=True)
    dst.mkdir(exist_ok=True)

    def chunk(a, b):
        return subprocess.check_output([str(exe), str(a), str(b)]).replace(b"\r\n", b"\n")

    for a, b in segments():
        if a < first:
            continue
        start = time.monotonic()
        path = dst / f"{kind}-{a}-{b}.txt"
        if path.exists():
            raise FileExistsError(path)
        cuts = [a] + [(a+(b-a)*j//jobs)//STEP*STEP for j in range(1,jobs)] + [b]
        with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
            data = b"".join(pool.map(chunk, cuts, cuts[1:]))
        pos = a
        for line in data.splitlines():
            v = list(map(int,line.split()))
            if len(v)!=(18 if kind=="scan" else 28) or v[:2]!=[pos,min((pos//STEP+1)*STEP,b)]:
                raise ValueError(line)
            pos = v[1]
        if pos != b:
            raise ValueError(pos)
        with path.open("xb") as out:
            out.write(data)
        print(a,b,len(data.splitlines()),round(time.monotonic()-start,1),
              hashlib.sha256(data).hexdigest(),flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("kind", choices=["scan","four"])
    p.add_argument("binary", type=Path)
    p.add_argument("destination", type=Path)
    p.add_argument("--jobs", type=int, choices=range(1,7), default=4)
    p.add_argument("--first", type=int, choices=[a for a,b in segments()], default=START)
    args = p.parse_args()
    produce(args.binary.resolve(),args.kind,args.jobs,args.destination,args.first)
