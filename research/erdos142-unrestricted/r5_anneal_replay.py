"""Verify witnesses from scratch. A nonzero count proves no upper bound."""
import json
from pathlib import Path
out=[]
for n in (117,118):
 p=json.loads(Path(f'work/r5-anneal-{n}.json').read_text());a=set(p['best_set'])
 assert len(a)==len(p['best_set'])==p['cardinality']
 assert min(a)>=1 and max(a)<=n
 forced={1,2,116,117} if n==117 else {1,2,3,116,117,118}
 assert forced<=a
 # Independent enumeration: choose first and second term from the candidate.
 bad=[]
 for u in sorted(a):
  for v in sorted(a):
   if v<=u:continue
   d=v-u
   if all(u+j*d in a for j in (2,3,4)):bad.append([u+j*d for j in range(5)])
 assert len(bad)==p['best_violations']
 out.append({'n':n,'cardinality':len(a),'violating_progressions':bad,'valid_AP_free_witness':not bad})
Path('work/r5-anneal-replay.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
