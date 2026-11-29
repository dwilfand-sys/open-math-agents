import numpy as np,json,time
from math import lcm
import sympy as sp
from scipy.linalg import qr
from scipy.sparse import csr_matrix,vstack
from scipy.optimize import linprog
from fractions import Fraction as F
R={int(a):int(b) for a,b in (z.split() for z in open('work/b003004.txt') if z.strip())};R[116]=68
out=[]
for N,K in [(117,69),(118,70)]:
 x=[F(65,113)]*N if N==117 else [F(31,54)]*N
 for i in ([1,2,116,117] if N==117 else [1,2,3,116,117,118]):x[i-1]=F(1)
 if N==118:
  for i in [4,5,114,115]:x[i-1]=F(1,2)
 windows=[];caps=[]
 for d in range(1,(N-1)//4+1):
  for b in range(1,N-4*d+1):
   for m in range(5,min(116,(N-b)//d+1)+1):windows.append(list(range(b-1,b-1+m*d,d)));caps.append(R[m])
 row=[];col=[]
 for i,w in enumerate(windows):row.extend([i]*len(w));col.extend(w)
 A=csr_matrix((np.ones(len(row)),(row,col)),shape=(len(windows),N));xf=np.array(list(map(float,x)));cf=np.array(caps);B=vstack([A,-A],format='csr')
 for j in range(3 if N==117 else 4,(N+1)//2+1):
  start=time.monotonic();t=x[j-1];tf=float(t)
  bounds=[(float(max(F(0),a-(1-t))),float(min(a,t))) for a in x];bounds[j-1]=(tf,tf)
  sol=linprog(np.zeros(N),A_ub=B,b_ub=np.r_[cf*tf,cf*(1-tf)-A@xf],A_eq=np.ones((1,N)),b_eq=[K*tf],bounds=bounds,method='highs',options={'time_limit':15})
  entry={'n':N,'coordinate':j,'status':int(sol.status),'seconds':time.monotonic()-start}
  if sol.success:
   active=[np.ones(N,dtype=int)];rhs=[K*t]
   for i,(w,b) in enumerate(zip(windows,caps)):
    value=sum(sol.x[k] for k in w);upper=b*t;lower=sum(x[k] for k in w)-b*(1-t)
    if abs(value-float(upper))<1e-7 or abs(value-float(lower))<1e-7:
     row=np.zeros(N,dtype=int);row[w]=1;active.append(row);rhs.append(upper if abs(value-float(upper))<1e-7 else lower)
   for i,(a,v) in enumerate(zip(x,sol.x)):
    lo=max(F(0),a-(1-t));hi=min(a,t)
    if i==j-1:lo=hi=t
    if abs(v-float(lo))<1e-7 or abs(v-float(hi))<1e-7:
     row=np.zeros(N,dtype=int);row[i]=1;active.append(row);rhs.append(lo if abs(v-float(lo))<1e-7 else hi)
   mat=np.array(active);_,_,piv=qr(mat.T.astype(float),pivoting=True,mode='economic');piv=piv[:N]
   eq=sp.Matrix(mat[piv].tolist());rr=sp.Matrix([sp.Rational(rhs[k].numerator,rhs[k].denominator) for k in piv])
   ans=list(sp.linsolve((eq,rr)))[0];z=[F(int(v.p),int(v.q)) for v in ans]
   D=lcm(*(a.denominator for a in x+z+[t]));X=[int(a*D) for a in x];Z=[int(a*D) for a in z];T=int(t*D)
   ok=sum(Z)==K*T and Z[j-1]==T and all(max(0,a-(D-T))<=v<=min(a,T) for a,v in zip(X,Z))
   if ok:
    for w,b in zip(windows,caps):
     v=sum(Z[i] for i in w);s0=sum(X[i] for i in w)
     if not(s0-b*(D-T)<=v<=b*T):ok=False;break
   entry['exact_rational_certificate']=ok
   if ok:entry['z']=[str(v) for v in z]
  out.append(entry);print(json.dumps({k:v for k,v in entry.items() if k!='z'}),flush=True)
  open('work/r5-split-all-results.json','w').write(json.dumps(out,indent=2)+'\n')
