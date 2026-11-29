"""Exact degree-three test of the recorded probability distributions."""
import gzip,json
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from math import prod
BASE=Path(__file__).resolve().parent
records=json.load(gzip.open(BASE/'r5-pair-distribution-certificates.json.gz','rt'));out=[]
for r in records:
    h=len(r['remainder']);mom={d:F(0) for d in [2,3]};Ldist={}
    for choices in product(*r['groups']):
        probability=prod(F(c['probability']) for c in choices);selected=set(r['fixed'])
        for c in choices:selected.update(c['selected'])
        L=r['k']-len(selected);Ldist[L]=Ldist.get(L,F(0))+probability
        for d in [2,3]:mom[d]+=probability*F(prod(range(L-d+1,L+1)),prod(range(h-d+1,h+1)))
    assert sum(Ldist.values())==1
    # Independent count-distribution convolution, without outcome products.
    counts={len(r['fixed']):F(1)}
    for group in r['groups']:
        g={}
        for c in group:g[len(c['selected'])]=g.get(len(c['selected']),F(0))+F(c['probability'])
        new={}
        for a,u in counts.items():
            for b,v in g.items():new[a+b]=new.get(a+b,F(0))+u*v
        counts=new
    assert {r['k']-a:b for a,b in counts.items()}==Ldist
    expression=sum(w*L*(L-1)*(2*L-h-2) for L,w in Ldist.items())/(h*(h-1)*(h-2))
    violation=2*mom[3]-mom[2]
    assert {6,11,16,21}<=set(r['remainder']) and 1 in r['fixed']
    assert expression==violation>0
    assert min(Ldist)>=r['k']-(r['n']-h)
    out.append({'n':r['n'],'h':h,'window':[1,6,11,16,21],'condition':[6,11],
        'pair_probability':str(mom[2]),'triple_probability':str(mom[3]),
        'positive_violation':str(violation),'conditional_window_sum':str(3+2*mom[3]/mom[2]),
        'valid_cap':4,'remainder_count_distribution':{str(k):str(v) for k,v in sorted(Ldist.items())},
        'independent_convolution_matches':True})
(BASE/'r5-two-coordinate-obstruction.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
