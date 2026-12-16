"""Recompute boundary, extremal and deterministically sampled blocks with both binaries."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
from pathlib import Path
import subprocess

TARGETS = {4598, 8198, 143648771762, 196581389882, 234740750858, 301780829852,
           431932882322, 482357355098}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("three", type=Path)
    p.add_argument("four", type=Path)
    p.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    args = p.parse_args()
    samples = []
    covered = set()
    for s in (args.root/"four/checked.log").read_text().splitlines():
        a,b = map(int,s.split()[:2])
        four = (args.root/"four/blocks"/f"four-{a}-{b}.txt").read_bytes().splitlines()
        directory = "computation" if a==2 else "extension/blocks"
        three = (args.root/directory/f"scan-{a}-{b}.txt").read_bytes().splitlines()
        if len(four)!=len(three):
            raise ValueError(a)
        tests = {0,len(four)-1}
        for j in range(3):
            seed = hashlib.sha256(f"{a}:{b}:{j}".encode()).digest()
            tests.add(int.from_bytes(seed,"big") % len(four))
        for i,row in enumerate(four):
            lo,hi = map(int,row.split()[:2])
            for x in TARGETS:
                if 2*lo<=x<2*hi:
                    covered.add(x)
                    tests.add(i)
        for i in sorted(tests):
            lo,hi = map(int,four[i].split()[:2])
            samples.append((lo,hi,three[i],four[i]))
    if covered!=TARGETS:
        raise ValueError(covered)

    def compare(row):
        lo,hi,t,f = row
        for exe,expected in ((args.three,t),(args.four,f)):
            result = subprocess.check_output([str(exe.resolve()),str(lo),str(hi)])
            if result.splitlines()!=[expected]:
                raise ValueError((lo,hi,exe))
        return hi-lo

    print("Blocks",len(samples),"specific targets covered",len(covered),flush=True)
    with ThreadPoolExecutor(3) as pool:
        print("Cases checked by each implementation",sum(pool.map(compare,samples)),flush=True)
    print("OK")


if __name__=="__main__":
    main()
