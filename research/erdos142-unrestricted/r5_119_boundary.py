"""Bounded integer feasibility test of W=120's necessary119-point witness."""
import json,time
from pathlib import Path
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
N=119;K=71
R={int(a):int(b) for a,b in (s.split() for s in Path('work/b003004.txt').read_text().splitlines() if s.strip())};R[116]=68
rows=[];cols=[];caps=[];windows=[]
for d in range(1,30):
 for a in range(1,N-4*d+1):
  for m in range(5,min(116,(N-a)//d+1)+1):
   w=list(range(a-1,a-1+m*d,d));j=len(caps)
   rows.extend([j]*m);cols.extend(w);caps.append(R[m]);windows.append(w)
j=len(caps);rows.extend([j]*N);cols.extend(range(N));caps.append(K)
A=coo_matrix((np.ones(len(rows)),(rows,cols)),shape=(j+1,N)).tocsc()
lo=np.zeros(N);hi=np.ones(N)
for a in [1,2,3,4,116,117,118,119]:lo[a-1]=1
for a in [5,115]:hi[a-1]=0
# Independently known seed with one point removed controls all window inequalities.
mask=632625408446542538220931436864347870
seed={a for a in range(1,119) if (mask>>a)&1};seed.remove(10)
assert len(seed)==69
assert all(sum(i+1 in seed for i in w)<=c for w,c in zip(windows,caps))
start=time.monotonic()
r=milp(np.zeros(N),integrality=np.ones(N),bounds=Bounds(lo,hi),constraints=LinearConstraint(A,np.r_[np.full(j,-np.inf),K],caps),options={'time_limit':45,'mip_rel_gap':0})
p={'n':N,'k':K,'windows':j,'status':int(r.status),'message':r.message,'seconds':time.monotonic()-start,'nodes':getattr(r,'mip_node_count',None),'certificate':False}
if r.x is not None:
 s={i+1 for i,v in enumerate(r.x) if v>0.5}
 bad=[(a,d) for d in range(1,30) for a in range(1,N-4*d+1) if all(a+i*d in s for i in range(5))]
 p.update(selected=sorted(s),independent_witness_check=(len(s)==K and not bad),bad_progressions=bad)
Path('work/r5-119-boundary.json').write_text(json.dumps(p,indent=2)+'\n');print(p)
