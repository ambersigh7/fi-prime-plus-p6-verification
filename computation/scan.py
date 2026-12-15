from pathlib import Path
from subprocess import Popen,PIPE
import sys,time,hashlib
first,end=map(int,sys.argv[1:])
out=Path(f'scan-{first}-{end}.txt')
def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()
print(time.ctime(),sha('near.c'),sha('near.exe'),flush=True)
started=time.perf_counter()
prev=first
with out.open('x',encoding='ascii',newline='\n') as f, Popen([str(Path('near.exe').resolve()),str(first),str(end)],stdout=PIPE) as process:
    for i,row in enumerate(process.stdout):
        nums=list(map(int,row.split()))
        assert len(nums)==18 and nums[0]==prev and nums[0]<nums[1]<=end and 0<=nums[2]+nums[3]<=nums[1]-nums[0]
        prev=nums[1]
        f.write(row.decode().strip()+'\n')
        f.flush()
        if (i+1)%256==0 or i in [0,15,63]:
            elapsed=time.perf_counter()-started
            print(time.ctime(),prev,round(elapsed,2),round((prev-first)/elapsed),flush=True)
    assert process.wait()==0 and prev==end
print(time.ctime(),sha(out),round(time.perf_counter()-started,1),flush=True)
