from fractions import Fraction as F
from math import comb
import json
rows=[]
for N,K in [(117,69),(118,70)]:
 x=[F(1)]*4+[F(65,113)]*113 if N==117 else [F(1)]*6+[F(1,2)]*4+[F(31,54)]*108
 assert len(x)==N and sum(x)==K
 U=sum(sorted(x,reverse=True)[:K]);assert U<K-27 and U>K-28
 for radius in range(27):assert U<=K-radius-1
 ball=sum(comb(K,j)*comb(N-K,j) for j in range(7));total=comb(N,K)
 rows.append({'n':N,'k':K,'fractional_total':str(sum(x)),'max_mass_in_any_k_subset':str(U),'radius6_cut_rhs':K-7,'radius26_cut_rhs':K-27,'first_radius_not_guaranteed_to_pass':27,'radius6_ball':str(ball),'all_k_subsets':str(total),'ball_fraction':str(F(ball,total)),'ball_fraction_decimal':float(F(ball,total))})
open('work/r5-distance-cut-barrier.json','w').write(json.dumps(rows,indent=2)+'\n')
print('All exact rational and count checks passed')
