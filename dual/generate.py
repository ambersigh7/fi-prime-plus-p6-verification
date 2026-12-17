import numpy as np
from math import floor
from pathlib import Path
def test(N,l,u,limit=.404):
 a=.125;g=.5-2*l; e=3.562*l
 f=1
 def peak(a,b,c):
  return b*(c-a)
 def cap(i):
  b,c=i/N,(i+1)/N
  if b>=.30:return 2.
  v=1/peak(b,c,g)
  if b<a:v=min(v,max(1/c,e/peak(b,c,a)))
  return v/(2*N)
 lo=round(u*N);hi=int(limit*N)
 rows=range(lo,hi)
 M=(N-3)//2
 cols=[(i,j,M-i-j) for i in rows for j in range(i+1,hi) if j<M-i-j<hi]
 n=len(rows);m=len(cols)
 A=np.zeros((n+1,m+n+1))
 for k,col in enumerate(cols):
  for i in col:A[i-lo,k]=1.
 A[:-1,m:-1]=np.eye(n)
 A[:-1,-1]=[cap(i) for i in rows]
 A[-1,:m]=-1.
 basis=list(range(m,m+n))
 for r in range(3000):
  i=np.argmin(A[-1,:-1])
  if A[-1,i]>-1.e-9:break
  j=min((A[q,-1]/A[q,i],basis[q],q) for q in range(n) if A[q,i]>1.e-8)[2]
  A[j]/=A[j,i]
  col=A[:,i].copy()
  col[j]=0
  A-=np.outer(col,A[j])
  basis[j]=i
  if A[-1,-1]>f+.015:break
 weights={cols[j]:A[k,-1] for k,j in enumerate(basis) if j<m and A[k,-1]>1.e-9}
 return A[-1,-1]-f,weights

if __name__=="__main__":
    N=229
    data=[]
    for j in range(15):
        margin,weights=test(N,j/N,(j+1)/N)
        terms=sorted((a,b,c,floor(x*100000)) for (a,b,c),x in weights.items() if x>=.00001)
        print(j,len(terms),sum(m for a,b,c,m in terms),max(c for a,b,c,m in terms),flush=True)
        data.extend((j,*row) for row in terms)
    Path(__file__).with_name("packets.tsv").write_bytes("".join(
        "\t".join(map(str,row))+"\n" for row in data).encode())
