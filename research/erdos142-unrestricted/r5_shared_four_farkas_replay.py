"""Solver-free verification of compact-model impossibility certificates."""
import gzip,json
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
BASE=Path(__file__).resolve().parent
reports=[]
for record,certificate in zip(json.load(gzip.open(BASE/'r5-pair-distribution-certificates.json.gz','rt')),json.load(open(BASE/'r5-shared-four-farkas.json'))):
 N=record['n'];x=list(map(F,record['x']));Y=[list(map(F,a)) for a in record['Y']]
 pair_positions=list(combinations(range(5),2));higher=list(combinations(range(5),3))+list(combinations(range(5),4));features=[()]+[(i,) for i in range(5)]+pair_positions
 types={};appearances={}
 for d in range(1,(N-1)//4+1):
  for a in range(N-4*d):
   W=[a+i*d for i in range(5)];rhs=tuple([F(1)]+[x[i] for i in W]+[Y[W[i]][W[j]] for i,j in pair_positions]);t=types.setdefault(rhs,len(types))
   for k,positions in enumerate(higher):appearances.setdefault(tuple(W[i] for i in positions),set()).add((t,k))
 edges=set()
 for entries in appearances.values():
  entries=sorted(entries)
  for q in entries[1:]:edges.add((entries[0],q))
 y=list(map(F,certificate['exact_farkas']['y']));cursor=0;total=F(0);coeff=[[F(0)]*31 for _ in types]
 for rhs,t in types.items():
  for positions,b in zip(features,rhs):
   weight=y[cursor];cursor+=1;total+=weight*b
   for mask in range(31):
    if all(mask&(1<<i) for i in positions):coeff[t][mask]+=weight
 for ((a,i),(b,j)) in sorted(edges):
  weight=y[cursor];cursor+=1
  for mask in range(31):
   if all(mask&(1<<k) for k in higher[i]):coeff[a][mask]+=weight
   if all(mask&(1<<k) for k in higher[j]):coeff[b][mask]-=weight
 assert cursor==len(y) and total<0 and all(v>=0 for row in coeff for v in row)
 assert str(total)==certificate['exact_farkas']['rhs_dot_y']
 reports.append({'n':N,'equations':cursor,'nonnegative_coefficients_checked':31*len(types),'negative_rhs':str(total),'all_checks_passed':True})
print(reports);(BASE/'r5-shared-four-farkas-replay.json').write_text(json.dumps(reports,indent=2)+'\n')
