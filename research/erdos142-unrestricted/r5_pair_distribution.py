"""Explicit coherent pair moments, generated from finite probability groups."""
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path
BASE=Path(__file__).resolve().parent

def construction(N):
    K=69 if N==117 else 70
    fixed=set([1,2,116,117] if N==117 else [1,2,3,116,117,118])
    p=F(65,113) if N==117 else F(31,54)
    half=set() if N==117 else {4,5,114,115}
    groups=[]
    triples=[(3,4,5),(113,114,115),(30,59,88)] if N==117 else [(30,59,88),(31,60,89)]
    for triple in triples:
        b=3*p-1
        groups.append([(set(a),prob/3) for size,prob in [(1,1-b),(2,b)] for a in combinations(triple,size)])
    if N==118:
        q=4*p-2
        for safe,danger,u,v in [(4,5,7,9),(115,114,110,112)]:
            groups.append([({danger,u},F(1,4)),({danger,v},F(1,4)),
                           ({safe,u},(1-q)/4),({safe,v},(1-q)/4),({safe,u,v},q/2)])
    domains=[set.union(*(s for s,w in g)) for g in groups]
    assert sum(map(len,domains))==len(set.union(*domains))
    special=set.union(*domains);rest=set(range(1,N+1))-fixed-special;h=len(rest)
    total_bulk=65 if N==117 else 62
    means=[];variances=[];marg={};cross={};within={}
    for domain,g in zip(domains,groups):
        assert sum(w for s,w in g)==1 and all(w>=0 for s,w in g)
        mu=sum(w*len(s-half) for s,w in g);mu2=sum(w*len(s-half)**2 for s,w in g)
        means.append(mu);variances.append(mu2-mu**2)
        for i in domain:
            marg[i]=sum(w for s,w in g if i in s)
            cross[i]=sum(w*len(s-half) for s,w in g if i in s)
            for j in domain:within[i,j]=sum(w for s,w in g if i in s and j in s)
    muL=total_bulk-sum(means);varL=sum(variances)
    assert muL==h*p
    # All sampled choices leave an integer number between 0 and h for the remainder.
    assert 0<=total_bulk-sum(max(len(s-half) for s,w in g) for g in groups)
    assert total_bulk-sum(min(len(s-half) for s,w in g) for g in groups)<=h
    x=[F(1) if i in fixed else F(1,2) if i in half else p for i in range(1,N+1)]
    assert all(marg[i]==x[i-1] for i in special)
    owner={i:k for k,d in enumerate(domains) for i in d}
    Y=[]
    for i in range(1,N+1):
        row=[]
        for j in range(1,N+1):
            if i==j:a=x[i-1]
            elif i in fixed or j in fixed:a=x[i-1]*x[j-1]
            elif i in rest and j in rest:a=(muL**2-muL+varL)/(h*(h-1))
            elif i in special and j in special:a=within[i,j] if owner[i]==owner[j] else marg[i]*marg[j]
            else:
                s=i if i in special else j
                a=(marg[s]*(total_bulk-sum(means)+means[owner[s]])-cross[s])/h
            row.append(a)
        Y.append(row)
    assert all(sum(row)==K*x[j] for j,row in enumerate(Y))
    return x,Y,{'n':N,'k':K,'bulk_marginal':str(p),'remainder_size':h,
        'groups':[[{'selected':sorted(s),'probability':str(w)} for s,w in g] for g in groups],
        'fixed':sorted(fixed),'half':sorted(half),'remainder':sorted(rest)}

if __name__=='__main__':
    import numpy as np
    R={int(a):int(b) for a,b in (z.split() for z in open(BASE/'b003004.txt') if z.strip())};R[116]=68
    out=[]
    for N in [117,118]:
        x,Y,desc=construction(N);xf=np.array(x,dtype=float);yf=np.array(Y,dtype=float);bad=[]
        for d in range(1,(N-1)//4+1):
            for b in range(N-4*d):
                for m in range(5,min(116,(N-1-b)//d+1)+1):
                    ids=list(range(b,b+m*d,d));v=yf[ids,:].sum(axis=0);s=xf[ids].sum()
                    hi=v-R[m]*xf;lo=s-v-R[m]*(1-xf)
                    if max(hi.max(),lo.max())>1e-8:bad.append((b+1,d,m,float(max(hi.max(),lo.max()))))
        print(N,'numerical violations',len(bad),bad[:10],flush=True)
        out.append(dict(desc,x=list(map(str,x)),Y=[list(map(str,row)) for row in Y],numerical_violations=bad))
    (BASE/'r5-pair-distribution-certificates.json').write_text(json.dumps(out,indent=2)+'\n')
