"""Trial-divide every p, ell and r retained in the five- and six-row maxima."""
from run_six import HERE,parts
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys,subprocess,hashlib
exe=Path(sys.argv[1]).resolve()
def verify(chunk):
    data=b"\n".join(chunk)+b"\n"
    n=int(subprocess.check_output([str(exe)],input=data))
    if n!=len(chunk):
        raise ValueError(n)
    return n
total=0
with ThreadPoolExecutor(7) as pool:
    for a,b in parts():
        raw=(HERE/"blocks"/f"six-{a}-{b}.txt").read_bytes()
        lines=raw.splitlines()
        n=sum(pool.map(verify,[lines[i:i+150] for i in range(0,len(lines),150)]))
        print(a,b,n,hashlib.sha256(raw).hexdigest(),flush=True)
        total+=n
print("blocks",total,"rows",11*total)
print("OK")
