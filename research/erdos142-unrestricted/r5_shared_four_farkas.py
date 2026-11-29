import gzip,json,time
import numpy as np
from fractions import Fraction as F
from itertools import combinations
from math import lcm
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from pathlib import Path
BASE=Path(__file__).resolve().parent
pairs=list(combinations(range(5),2));triples=list(combinations(range(5),3))+list(combinations(range(5),4));masks=list(range(31))
features=[()]+[(i,) for i in range(5)]+pairs
A=[[int(all(s>>i&1 for i in f)) for s in masks] for f in features]
T=[[int(all(s>>i&1 for i in f)) for s in masks] for f in triples]
results=[]
for record in json.load(gzip.open(BASE/'r5-pair-distribution-certificates.json.gz','rt')):
 N=record['n'];x=list(map(F,record['x']));Y=[list(map(F,a)) for a in record['Y']];types={};windows=[];shared={}
 for d in range(1,(N-1)//4+1):
  for a in range(N-4*d):
   w=tuple(a+k*d for k in range(5));rhs=tuple([F(1)]+[x[i] for i in w]+[Y[w[i]][w[j]] for i,j in pairs])
   typ=types.setdefault(rhs,len(types));windows.append((w,typ))
   for ti,t in enumerate(triples):shared.setdefault(tuple(w[i] for i in t),set()).add((typ,ti))
 rr=[];cc=[];vv=[];rhs=[]
 def add(coeff,value):
  k=len(rhs);rhs.append(value)
  for c,v in coeff.items():
   if v:rr.append(k);cc.append(c);vv.append(v)
 for b,typ in types.items():
  for row,val in zip(A,b):add({31*typ+j:v for j,v in enumerate(row) if v},val)
 equalities=set()
 for entries in shared.values():
  entries=sorted(entries)
  for item in entries[1:]:equalities.add((entries[0],item))
 for ((a,i),(b,j)) in sorted(equalities):
  coeff={31*a+k:v for k,v in enumerate(T[i]) if v}
  for k,v in enumerate(T[j]):
   if v:coeff[31*b+k]=coeff.get(31*b+k,0)-v
  add(coeff,F(0))
 M=coo_matrix((vv,(rr,cc)),shape=(len(rhs),31*len(types))).tocsr();start=time.monotonic()
 sol=linprog(np.zeros(M.shape[1]),A_eq=M,b_eq=list(map(float,rhs)),bounds=(0,None),method='highs',options={'time_limit':45})
 result={'n':N,'windows':len(windows),'types':len(types),'variables':M.shape[1],'equations':M.shape[0],'status':int(sol.status),'seconds':time.monotonic()-start}
 if sol.status==2:
  dual=linprog(np.array(list(map(float,rhs))),A_ub=-M.T,b_ub=np.zeros(M.shape[1]),bounds=[(-1,1)]*M.shape[0],method='highs',options={'time_limit':30})
  if dual.success:
   MT=M.T.tocsr()
   for den in [1,2,6,12,120,10000]:
    y=[F(float(v)).limit_denominator(den) for v in dual.x]
    value=sum(a*b for a,b in zip(rhs,y));ok=value<0
    if ok:
     for j in range(MT.shape[0]):
      v=sum(y[i]*int(a) for i,a in zip(MT.indices[MT.indptr[j]:MT.indptr[j+1]],MT.data[MT.indptr[j]:MT.indptr[j+1]]))
      if v<0:ok=False;break
    if ok:
     result['exact_farkas']={'y':[str(v) for v in y],'rhs_dot_y':str(value),'denominator_bound':den};break
 if sol.success:
  D=lcm(*(r.denominator for r in rhs));exact=None
  for bound in [1,2,12,120,10000,1000000]:
   values=[F(float(v)*D).limit_denominator(bound)/D for v in sol.x]
   ok=all(v>=0 for v in values)
   if ok:
    for i,b in enumerate(rhs):
     value=sum(values[j]*int(v) for j,v in zip(M.indices[M.indptr[i]:M.indptr[i+1]],M.data[M.indptr[i]:M.indptr[i+1]]))
     if value!=b:ok=False;break
   if ok:exact=values;result['rounding_bound']=bound;break
  result['exact_rational_replay']=exact is not None
  if exact:result['weights']=[[str(v) for v in exact[31*i:31*(i+1)]] for i in range(len(types))]
  result['numeric_max_residual']=float(np.max(np.abs(M@sol.x-np.array(list(map(float,rhs))))))
 results.append(result);print({k:v for k,v in result.items() if k not in ['weights','exact_farkas']},flush=True)
 (BASE/'r5-shared-four-farkas.json').write_text(json.dumps(results,indent=2)+'\n')
