// Bounded heuristic; NEVER an exhaustive upper-bound certificate.
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <fstream>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
int main(){
 for(int n:{117,118}){
  int K=n==117?69:70;
  vector<array<int,5>> ap;vector<vector<int>> inc(n+1);
  for(int d=1;4*d<n;d++)for(int a=1;a+4*d<=n;a++){
   array<int,5> w;for(int j=0;j<5;j++)w[j]=a+j*d;
   int z=ap.size();ap.push_back(w);for(int x:w)inc[x].push_back(z);
  }
  // Draconna desk #200424: bit x selects integer x (decimal mask in notes).
  __uint128_t mask=0;string s="632625408446542538220931436864347870";
  for(char c:s)mask=mask*10+c-'0';
  vector<int> base(n+1),x,cnt(ap.size()),best;
  for(int i=1;i<=n;i++)base[i]=(mask>>i)&1;
  auto forced=[&](int i){return n==117?(i<=2||i>=116):(i<=3||i>=116);};
  vector<int> movable;for(int i=1;i<=n;i++)if(!forced(i))movable.push_back(i);
  mt19937_64 rng(202611291450ULL+n);uniform_real_distribution<double> unif(0,1);
  int bestE=10000,energy=0,maxdist=0;long long trials=0,accepted=0,restarts=0;
  auto change=[&](int i,int delta){for(int z:inc[i]){energy-=cnt[z]==5;cnt[z]+=delta;energy+=cnt[z]==5;}x[i]+=delta;};
  auto start=chrono::steady_clock::now();
  while(chrono::duration<double>(chrono::steady_clock::now()-start).count()<30 && bestE>0){
   x=base;fill(cnt.begin(),cnt.end(),0);energy=0;
   for(int z=0;z<(int)ap.size();z++){for(int i:ap[z])cnt[z]+=x[i];energy+=cnt[z]==5;}
   if(energy<bestE){bestE=energy;best=x;}restarts++;
   // Every restart follows a high-temperature exploratory phase, then cools.
   for(int t=0;t<100000&&bestE>0;t++){
    int u,v;do{u=movable[rng()%movable.size()];}while(!x[u]);
    do{v=movable[rng()%movable.size()];}while(x[v]);
    int old=energy;change(u,-1);change(v,1);trials++;
    double T=0.08+1.5*pow(1.0-double(t)/100000,3);
    if(energy<=old||unif(rng)<exp((old-energy)/T))accepted++;
    else{change(v,-1);change(u,1);}
    int dist=0;for(int i=1;i<=n;i++)dist+=base[i]&&!x[i];maxdist=max(maxdist,dist);
    if(energy<bestE){bestE=energy;best=x;}
    if(t%1000==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>=30)break;
   }
  }
  string fn="work/r5-anneal-"+to_string(n)+".json";ofstream f(fn);
  f<<"{\"n\":"<<n<<",\"cardinality\":"<<K<<",\"seed\":"<<202611291450ULL+n<<",\"trials\":"<<trials<<",\"accepted\":"<<accepted<<",\"restarts\":"<<restarts<<",\"max_replacement_distance\":"<<maxdist<<",\"best_violations\":"<<bestE<<",\"best_set\":[";
  bool first=true;for(int i=1;i<=n;i++)if(best[i]){if(!first)f<<",";f<<i;first=false;}f<<"]}\n";
  cout<<n<<" best="<<bestE<<" trials="<<trials<<" max distance="<<maxdist<<endl;
 }
}
