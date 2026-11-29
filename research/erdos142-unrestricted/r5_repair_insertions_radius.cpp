// Independent insertion-first replay: reduce every insertion set to a hitting-set problem.
#include <vector>
#include <unordered_map>
#include <iostream>
#include <string>
using U=__uint128_t;using I=unsigned long long;
U A;int N,rad;std::vector<int> missing;std::unordered_map<I,std::vector<U>> req;I cases=0,nodes=0,solutions=0,zero=0;
U bit(int i){return U(1)<<i;}int pop(U x){return __builtin_popcountll((I)x)+__builtin_popcountll((I)(x>>64));}
bool solve(const std::vector<U>&v,int k){nodes++;if(v.empty())return true;U e=v[0];for(U x:v)if(pop(x)<pop(e))e=x;if(e==0||k==0)return false;U used=0;int disjoint=0;for(U x:v)if(!(used&x)){used|=x;if(++disjoint>k)return false;}while(e){U b=e&(-e);e^=b;std::vector<U>w;for(U x:v)if(!(x&b))w.push_back(x);if(solve(w,k-1))return true;}return false;}
void check(I ins){cases++;std::vector<U> v=req[0];for(I z=ins;z;z=(z-1)&ins){auto it=req.find(z);if(it!=req.end())for(U x:it->second){if(!x){zero++;return;}v.push_back(x);}}if(solve(v,rad))solutions++;}
void enumerate(int start,int k,I ins){if(!k){check(ins);return;}for(int j=start;j+k<=(int)missing.size();j++)enumerate(j+1,k-1,ins|(I(1)<<j));}
int main(int argc,char**argv){N=std::stoi(argv[1]);rad=std::stoi(argv[2]);A=0;for(char c:std::string("632625408446542538220931436864347870"))A=A*10+c-'0';A&=bit(N+1)-1;int idx[119];for(int i=1;i<=N;i++)if(!(A&bit(i))){idx[i]=missing.size();missing.push_back(i);}for(int d=1;4*d<N;d++)for(int b=1;b+4*d<=N;b++){I missingmask=0;U oldmask=0;for(int j=0;j<5;j++){int x=b+j*d;if(A&bit(x))oldmask|=bit(x);else missingmask|=I(1)<<idx[x];}req[missingmask].push_back(oldmask);}enumerate(0,rad,0);std::cout<<"{\"n\":"<<N<<",\"radius\":"<<rad<<",\"insertion_sets\":"<<cases<<",\"hitting_set_nodes\":"<<nodes<<",\"all_new_AP_rejections\":"<<zero<<",\"feasible_insertion_sets\":"<<solutions<<",\"complete\":true}\n";return 0;}
