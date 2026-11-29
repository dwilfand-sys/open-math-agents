"""Exact finite audit, independent of the symbolic parity proof; no solver."""
import json
from pathlib import Path
reports=[]
for k in range(4,202,2):
 n=3*k-2
 masks={d:[sum(1<<(a+i*d-1) for i in range(k)) for a in range(1,n-(k-1)*d+1)] for d in (1,2,3)}
 candidates=[];valid=[]
 for u in range(1,k+1):
  for v in range(n-k+1,n+1):
   h=(1<<(u-1))|(1<<(v-1))
   if all(h&w for d in (1,2) for w in masks[d]):
    candidates.append([u,v])
    if all(h&w for w in masks[3]):valid.append([u,v])
 assert candidates==[[k,2*k-1]]
 assert valid==([[k,2*k-1]] if k%6==4 else [])
 h=sum(1<<(x-1) for x in (k,2*k-1,n))
 assert all(h&w for ms in masks.values() for w in ms)
 # Check the largest smaller interval; all other intervals are restrictions.
 h=(1<<(k-1))|(1<<(2*k-2))
 assert all(h&w for ms in masks.values() for w in ms if w.bit_length()<n)
 reports.append({'k':k,'n':n,'candidate_pairs_tested':k*k,'two_hole_candidates_after_steps1_2':candidates,'valid_two_hole_sets':valid,'formula_value':n-2 if k%6==4 else n-3})
Path(__file__).with_name('rk-even-boundary-audit.json').write_text(json.dumps(reports,indent=2)+'\n')
print('Passed',len(reports),'even k values; tested',sum(r['candidate_pairs_tested'] for r in reports),'pairs')
