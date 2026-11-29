import json
from pathlib import Path
rows=[];tested=0
for k in (3,4,5):
 ts=[]
 for n in range(16):
  aps=[sum(1<<(a+j*d) for j in range(k)) for d in range(1,n+1) for a in range(n-(k-1)*d)]
  hole_min=n
  possible=[False]*(n+2)
  for h in range(1<<n):
   tested+=1
   if all(h&w for w in aps):
    c=h.bit_count();hole_min=min(hole_min,c)
    for r in range(c+1,n+2):possible[r]=True
  assert all(possible[r]==(hole_min<=r-1) for r in range(1,n+2))
  if ts:assert hole_min-ts[-1] in (0,1)
  ts.append(hole_min)
 rows.append({'k':k,'hole_minima_N_0_to_15':ts})
p={'subsets_checked':tested,'rows':rows,'scope':'small convention audit, no result at117/118'}
Path('work/r5-threshold-check.json').write_text(json.dumps(p,indent=2)+'\n');print(p)
