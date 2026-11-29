"""Independent rational certificate replay; no solver or linear algebra library."""
import json,gzip
from pathlib import Path
from fractions import Fraction as F
from math import lcm
R={int(a):int(b) for a,b in (z.split() for z in open('work/b003004.txt') if z.strip())};R[116]=68
certs=json.load(gzip.open('work/r5-split-all-results.json.gz','rt')) if Path('work/r5-split-all-results.json.gz').exists() else json.load(open('work/r5-split-all-results.json'));seen=set();checks=0
for row in certs:
 assert row['exact_rational_certificate']
 N=row['n'];K=69 if N==117 else 70;j=row['coordinate']
 x=[F(65,113)]*N if N==117 else [F(31,54)]*N
 for i in ([1,2,116,117] if N==117 else [1,2,3,116,117,118]):x[i-1]=F(1)
 if N==118:
  for i in [4,5,114,115]:x[i-1]=F(1,2)
 z=list(map(F,row['z']));t=x[j-1];D=lcm(*(a.denominator for a in x+z+[t]));X=[int(a*D) for a in x];Z=[int(a*D) for a in z];T=int(t*D)
 assert len(Z)==N and sum(Z)==K*T and Z[j-1]==T
 assert all(0<=b<=T and 0<=a-b<=D-T for a,b in zip(X,Z))
 # Different enumeration: complete residue rows, with all contiguous windows.
 for d in range(1,(N-1)//4+1):
  for residue in range(d):
   xx=[X[i] for i in range(residue,N,d)];zz=[Z[i] for i in range(residue,N,d)]
   px=[0];pz=[0]
   for a,b in zip(xx,zz):px.append(px[-1]+a);pz.append(pz[-1]+b)
   for a in range(len(xx)):
    for b in range(a+5,min(len(xx),a+116)+1):
     cap=R[b-a];v=pz[b]-pz[a];u=px[b]-px[a]
     assert v<=cap*T and u-v<=cap*(D-T);checks+=2
 seen.add((N,j))
expected={(117,j) for j in range(3,60)}|{(118,j) for j in range(4,60)}
assert seen==expected,(len(seen),len(expected))
out={'certificates':len(seen),'branch_window_inequalities':checks,'all_coordinates_covered_using_reflection':True,'mismatches':0}
open('work/r5-split-replay.json','w').write(json.dumps(out,indent=2)+'\n');print(out)
