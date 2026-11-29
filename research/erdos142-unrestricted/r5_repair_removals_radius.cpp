#include <vector>
#include <iostream>
#include <string>
#include <fstream>
using U=__uint128_t;using I=unsigned long long;
U A,bad;int rad;std::vector<int> selected,missing;std::vector<U> edges[119];I hit=0,miss=0,nodes=0,leaves=0;
U bit(int i){return U(1)<<i;}
void visit(U S,const std::vector<int>&v,int k){nodes++;if(k==0){leaves++;return;}std::vector<int> legal;for(int x:v){bool ok=true;for(U e:edges[x])if((S&e)==e){ok=false;break;}if(ok)legal.push_back(x);}if((int)legal.size()<k)return;for(int i=0;i+k<=(int)legal.size();i++){std::vector<int>w(legal.begin()+i+1,legal.end());visit(S|bit(legal[i]),w,k-1);}}
void remove(int start,int k,U D){if(!k){if(!(D&bad)){miss++;return;}hit++;visit(A^D,missing,rad);return;}for(int i=start;i+k<=(int)selected.size();i++)remove(i+1,k-1,D|bit(selected[i]));}
int main(int argc,char**argv){int N=std::stoi(argv[1]);rad=std::stoi(argv[2]);std::string m="632625408446542538220931436864347870";A=0;for(char c:m)A=A*10+c-'0';A&=(bit(N+1)-1);for(int i=1;i<=N;i++)((A&bit(i))?selected:missing).push_back(i);int bc=0;for(int d=1;4*d<N;d++)for(int b=1;b+4*d<=N;b++){U e=0;for(int j=0;j<5;j++)e|=bit(b+j*d);if((A&e)==e){bad=e;bc++;}for(int x:missing)if(e&bit(x))edges[x].push_back(e^bit(x));}if(bc!=1)return 2;remove(0,rad,0);std::cout<<"{\"n\":"<<N<<",\"radius\":"<<rad<<",\"removal_cases\":"<<hit<<",\"removals_rejected_by_original_AP\":"<<miss<<",\"insertion_nodes\":"<<nodes<<",\"feasible_leaves\":"<<leaves<<",\"complete\":true}\n";return 0;}
