"""Independent standard-library replay of local marginal certificates."""
import gzip,json
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
from math import lcm
BASE=Path(__file__).resolve().parent
source=json.load(gzip.open(BASE/'r5-pair-distribution-certificates.json.gz','rt'))
certs=json.load(open(BASE/'r5-shared-local-marginals.json'));reports=[]
for record,cert in zip(source,certs):
 if not cert.get('exact_rational_replay'):continue
 N=record['n'];X=list(map(F,record['x']));Y=[list(map(F,r)) for r in record['Y']]
 types={};moments={};window_count=0;repeats=0
 for step in range(1,(N-1)//4+1):
  for first in range(N-4*step):
   W=[first+i*step for i in range(5)]
   key=tuple([F(1)]+[X[i] for i in W]+[Y[W[i]][W[j]] for i,j in combinations(range(5),2)])
   typ=types.setdefault(key,len(types));weights=list(map(F,cert['weights'][typ]));D=lcm(*(p.denominator for p in weights));weights=[int(p*D) for p in weights]
   assert len(weights)==31 and min(weights)>=0 and sum(weights)==D
   for size in [1,2,3]:
    for positions in combinations(range(5),size):
     points=tuple(W[i] for i in positions)
     value=F(sum(p for mask,p in enumerate(weights) if all(mask&(1<<i) for i in positions)),D)
     if size==1:assert value==X[points[0]]
     if size==2:assert value==Y[points[0]][points[1]]
     if points in moments:assert moments[points]==value;repeats+=1
     else:moments[points]=value
   window_count+=1
 reports.append({'n':N,'windows':window_count,'types':len(types),'shared_subset_comparisons':repeats,'distinct_triples':sum(len(k)==3 for k in moments),'all_checks_passed':True})
print(reports);(BASE/'r5-shared-local-replay.json').write_text(json.dumps(reports,indent=2)+'\n')
