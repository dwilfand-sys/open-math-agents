#define main search_main
#include "r5_repair_insertions_radius.cpp"
#undef main
#include <cassert>
int main(){I seed=142;int checked=0;for(int trial=0;trial<3000;trial++){std::vector<U>v;for(int j=0;j<trial%13;j++){seed=seed*6364136223846793005ULL+1;v.push_back((seed>>32)&255);}int k=trial%6;bool expected=false;for(int m=0;m<256;m++)if(__builtin_popcount((unsigned)m)<=k){bool ok=true;for(U e:v)if(!(e&m)){ok=false;break;}if(ok){expected=true;break;}}assert(solve(v,k)==expected);checked++;}std::cout<<"{\"small_hypergraph_controls\":"<<checked<<",\"mismatches\":0}\n";}
