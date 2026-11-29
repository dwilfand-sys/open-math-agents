from itertools import combinations
from pathlib import Path
import json
count=0
for N in range(5,10):
 aps=[set(a+i*d for i in range(5)) for d in range(1,(N-1)//4+1) for a in range(N-4*d)]
 for mask in range(1<<N):
  S={i for i in range(N) if mask>>i&1};K=len(S)
  if any(W<=S for W in aps):continue
  for i,j in combinations(range(N),2):
   y=int(i in S and j in S)
   assert sum(int({i,j,k}<=S) for k in range(N) if k not in [i,j])==(K-2)*y
   for W in aps:
    if i in W and j in W:assert sum(int({i,j,k}<=S) for k in W)<=4*y
  count+=1
out={'n_range':[5,9],'valid_sets_checked':count,'all_passed':True}
Path(__file__).with_name('r5-global-triples-controls.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
