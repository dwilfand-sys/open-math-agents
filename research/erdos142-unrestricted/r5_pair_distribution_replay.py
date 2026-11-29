"""Independent integer replay of pair certificate JSON; no numerical libraries."""
import json,gzip
from fractions import Fraction as F
from math import lcm
from pathlib import Path
BASE=Path(__file__).resolve().parent
R={int(a):int(b) for a,b in (z.split() for z in open(BASE/'b003004.txt') if z.strip())};R[116]=68
results=[]
for record in json.load(gzip.open(BASE/'r5-pair-distribution-certificates.json.gz','rt')) if (BASE/'r5-pair-distribution-certificates.json.gz').exists() else json.load(open(BASE/'r5-pair-distribution-certificates.json')):
    N=record['n'];K=record['k'];x=list(map(F,record['x']));Y=[list(map(F,row)) for row in record['Y']]
    D=lcm(*(a.denominator for a in x),*(a.denominator for row in Y for a in row))
    X=[int(a*D) for a in x];M=[[int(a*D) for a in row] for row in Y]
    assert len(X)==len(M)==N and all(len(row)==N for row in M)
    assert sum(X)==K*D
    for j in range(N):
        assert M[j][j]==X[j] and sum(M[j])==K*X[j]
        for i in range(N):
            assert M[i][j]==M[j][i]
            assert max(0,X[i]+X[j]-D)<=M[i][j]<=min(X[i],X[j])
    checks=0
    for step in range(1,(N-1)//4+1):
        for residue in range(step):
            ids=list(range(residue,N,step));px=[0];py=[[0]*N]
            for i in ids:
                px.append(px[-1]+X[i]);py.append([a+b for a,b in zip(py[-1],M[i])])
            for a in range(len(ids)):
                for b in range(a+5,min(len(ids),a+116)+1):
                    cap=R[b-a];s=px[b]-px[a]
                    for j in range(N):
                        value=py[b][j]-py[a][j]
                        assert value<=cap*X[j] and s-value<=cap*(D-X[j])
                        checks+=2
    worst=F(0)
    for j in range(N):
        for v,den in [(M[j],X[j]),([a-b for a,b in zip(X,M[j])],D-X[j])]:
            if den:worst=max(worst,F(sum(sorted(v,reverse=True)[:K]),den))
    # Check PSD structurally, by an explicit distribution; no eigenvalue numerics.
    # This replay verifies entries from independently enumerated group outcomes.
    groups=record['groups'];fixed=set(record['fixed']);half=set(record['half']);rest=set(record['remainder']);h=len(rest)
    from itertools import product
    exactx=[F(0)]*N;exactY=[[F(0)]*N for _ in range(N)];outcomes=0
    for choices in product(*groups):
        probability=F(1);selected=set(fixed)
        for g in choices:probability*=F(g['probability']);selected.update(g['selected'])
        count=K-len(selected);assert 0<=count<=h
        a=F(count,h);b=F(count*(count-1),h*(h-1));outcomes+=1
        # Conditional on the groups choose a uniform count-subset of the remainder.
        for i in range(1,N+1):
            xi=F(1) if i in selected else a if i in rest else F(0)
            exactx[i-1]+=probability*xi
            for j in range(1,N+1):
                if i==j:entry=xi
                elif i in rest and j in rest:entry=b
                elif i in selected:entry=F(1) if j in selected else a if j in rest else F(0)
                elif j in selected:entry=a if i in rest else F(0)
                else:entry=F(0)
                exactY[i-1][j-1]+=probability*entry
    assert exactx==x and exactY==Y
    row={'N':N,'K':K,'pair_matrices':1,'branch_window_inequalities':checks,
         'explicit_group_outcomes':outcomes,'exact_distribution_reconstruction':True,
         'maximum_conditional_top_k_mass':str(worst),'all_checks_passed':True}
    results.append(row);print(row,flush=True)
(BASE/'r5-pair-distribution-replay.json').write_text(json.dumps(results,indent=2)+'\n')
