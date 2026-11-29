"""Exact, solver-free combination audit of saved coordinate-split certificates.
Run from the project root. Integer comparisons after clearing denominators.
Prior r5_split_replay.py checks AP constraints independently.
"""
import gzip,json
from fractions import Fraction as F
from math import lcm
from pathlib import Path
records=json.load(gzip.open('work/r5-split-all-results.json.gz','rt'))
mask=632625408446542538220931436864347870
out=[]
for N,K in [(117,69),(118,70)]:
    x=[F(65,113)]*N if N==117 else [F(31,54)]*N
    for i in ([1,2,116,117] if N==117 else [1,2,3,116,117,118]):x[i-1]=F(1)
    if N==118:
        for i in [4,5,114,115]:x[i-1]=F(1,2)
    A=[i for i in range(N) if (mask>>(i+1))&1]
    assert len(A)==K
    centers=[A,[N-1-i for i in A]]
    worst=(F(0),0,0);local=(F(0),0,0);seen=set();details=[]
    for row in records:
        if row['n']!=N:continue
        j=row['coordinate'];z=list(map(F,row['z']));t=x[j-1]
        D=lcm(*(v.denominator for v in x+z+[t]))
        X=[int(v*D) for v in x];Z=[int(v*D) for v in z];T=int(t*D)
        assert sum(Z)==K*T and Z[j-1]==T
        for side,(v,den) in enumerate([(Z,T),([a-b for a,b in zip(X,Z)],D-T)]):
            assert den>0 and len(v)==N and all(0<=a<=den for a in v)
            assert sum(v)==K*den
            # Maximum over EVERY K-element center is the sum of K largest entries.
            top=sum(sorted(v,reverse=True)[:K])
            assert top<=(K-12)*den
            mass=F(top,den);worst=max(worst,(mass,j,side))
            for center in centers:
                val=sum(v[i] for i in center)
                assert val<=(K-7)*den
                local=max(local,(F(val,den),j,side))
            details.append({'coordinate':j,'side':side,'top_k_mass':str(mass)})
        seen.add(j)
    assert seen==set(range(3 if N==117 else 4,60))
    # Failure at radius12 is only failure of these PARTICULAR decompositions.
    assert worst[0]>K-13
    out.append({'N':N,'K':K,'certificates':len(seen),'universal_radius':11,
        'maximum_top_k_mass':str(worst[0]),'worst_coordinate':worst[1],
        'worst_side':worst[2],'radius11_rhs':K-12,
        'source_and_reflection_maximum':str(local[0]),
        'source_worst_coordinate':local[1],'source_worst_side':local[2],
        'radius6_rhs':K-7,'details':details})
Path('work/r5-combined-split-barrier.json').write_text(json.dumps(out,indent=2)+'\n')
for row in out:print({k:v for k,v in row.items() if k!='details'})
