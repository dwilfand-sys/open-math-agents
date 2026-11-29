"""Bounded global triple-moment feasibility experiment (not a proof)."""
import gzip,json,time
from pathlib import Path
from itertools import combinations
from fractions import Fraction as F
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
BASE=Path(__file__).resolve().parent;out=[]
for rec in json.load(gzip.open(BASE/'r5-pair-distribution-certificates.json.gz','rt')):
 N=rec['n'];K=rec['k'];xf=list(map(F,rec['x']));yf=[list(map(F,r)) for r in rec['Y']];x=np.array(xf,float);Y=np.array(yf,float)
 free=[i for i in range(N) if xf[i]!=1];fixed=set(range(N))-set(free);pairs=list(combinations(free,2));pindex={p:i for i,p in enumerate(pairs)};triples=list(combinations(free,3));tindex={t:i for i,t in enumerate(triples)}
 ts=np.array(triples);i,j,k=ts.T
 low=np.maximum.reduce([np.zeros(len(ts)),Y[i,j]+Y[i,k]-x[i],Y[i,j]+Y[j,k]-x[j],Y[i,k]+Y[j,k]-x[k]])
 high=np.minimum.reduce([Y[i,j],Y[i,k],Y[j,k],1-x[i]-x[j]-x[k]+Y[i,j]+Y[i,k]+Y[j,k]])
 assert np.min(high-low)>-1e-12
 er=[];ec=[]
 for t,idx in tindex.items():
  for p in combinations(t,2):er.append(pindex[p]);ec.append(idx)
 E=coo_matrix((np.ones(len(er)),(er,ec)),shape=(len(pairs),len(triples))).tocsr();eb=np.array([(K-2-len(fixed))*Y[i,j] for i,j in pairs])
 ur=[];uc=[];uv=[];ub=[];windows=0
 # Window inequality multiplied by two selected coordinates INSIDE that window.
 for step in range(1,(N-1)//4+1):
  for first in range(N-4*step):
   W=tuple(first+s*step for s in range(5));windows+=1
   for a,b in combinations(W,2):
    rhs=4*Y[a,b];coeff={}
    for c in W:
     mon=set([a,b,c]);mon-=fixed
     if len(mon)==0:rhs-=1
     elif len(mon)==1:rhs-=x[next(iter(mon))]
     elif len(mon)==2:
      u,v=sorted(mon);rhs-=Y[u,v]
     else:
      q=tindex[tuple(sorted(mon))];coeff[q]=coeff.get(q,0)+1
    if not coeff:assert rhs>=-1e-10;continue
    row=len(ub);ub.append(rhs)
    for q,v in coeff.items():ur.append(row);uc.append(q);uv.append(v)
 U=coo_matrix((uv,(ur,uc)),shape=(len(ub),len(triples))).tocsr()
 start=time.monotonic();sol=linprog(np.zeros(len(triples)),A_eq=E,b_eq=eb,A_ub=U,b_ub=ub,bounds=np.c_[low,high],method='highs',options={'time_limit':45})
 r={'n':N,'variables':len(triples),'global_pair_equalities':len(pairs),'conditioned_ap_inequalities':len(ub),'windows':windows,'status':int(sol.status),'message':sol.message,'seconds':time.monotonic()-start,'exact_certificate':False}
 if sol.success:
  r['max_eq_residual']=float(np.max(np.abs(E@sol.x-eb)));r['max_inequality_violation']=float(np.max(U@sol.x-ub));np.savez_compressed(BASE/f'r5-global-triples-{N}-numeric.npz',values=sol.x)
 out.append(r);print(r,flush=True);(BASE/'r5-global-triples-results.json').write_text(json.dumps(out,indent=2)+'\n')
