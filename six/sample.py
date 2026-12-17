"""Recompute the blocks containing all four thresholds and both sorts of extremal points."""
from run_six import HERE,parts
from pathlib import Path
import sys,subprocess
from concurrent.futures import ThreadPoolExecutor

TARGETS = (4598,8198,9938,14468,234740750858,301780829852,392523023168,519569882432,
           881229933422,791526951482,700497511622,941240144708,1000000000000)


def main():
    three,four,six=[Path(x).resolve() for x in sys.argv[1:]]
    seen=set()
    blocks=[]
    for a,b in parts():
        targets=[x for x in TARGETS if a<=x//2<b]
        if not targets:
            continue
        base=HERE.parent
        path3=base/("computation" if a==2 else "extension/blocks" if a<331000000001
                    else "trillion/blocks")/f"scan-{a}-{b}.txt"
        path4=base/("four/blocks" if a<331000000001 else "trillion/blocks")/f"four-{a}-{b}.txt"
        path6=HERE/"blocks"/f"six-{a}-{b}.txt"
        for lines in zip(*(p.read_bytes().splitlines() for p in (path3,path4,path6)),strict=True):
            lo,hi=map(int,lines[0].split()[:2])
            covered={x for x in targets if lo<=x//2<hi}
            if covered:
                seen.update(covered)
                blocks.append((lo,hi,lines))
    if seen!=set(TARGETS):
        raise ValueError(seen)
    def check(block):
        a,b,lines=block
        for binary,line in zip((three,four,six),lines):
            actual=subprocess.check_output([str(binary),str(a),str(b)])
            if actual.splitlines()!=[line]:
                raise ValueError((binary.name,a,b))
        return b-a
    with ThreadPoolExecutor(3) as pool:
        n=sum(pool.map(check,blocks))
    print("targets",len(seen),"blocks",len(blocks),"inputs per program",n)
    print("OK")


if __name__=="__main__":
    main()
