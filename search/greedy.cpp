// Can the best-clearance cell be chosen to allow greedy deletions?
// g++ -O3 -std=c++20 greedy.cpp -o greedy
// ./greedy minHeight maxHeight [shard shardCount]
// Define ANY_CELL to try all feasible cells, or FREE_ORDER to branch on
// both deletions at an optimum. With neither macro the choice is greedy
// and the initial cell is required to be optimal.
// ALL_OPTIMA tests all maximizing cells with flexible deletion order.
#ifdef ALL_OPTIMA
#ifdef ANY_CELL
#error ALL_OPTIMA is incompatible with ANY_CELL
#endif
#ifndef FREE_ORDER
#define FREE_ORDER
#endif
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using Mask=uint64_t;
Mask bit(int v){return Mask(1)<<(v-1);}
struct Ratio {
 int p,q;
 bool operator<(Ratio b) const {return p*b.q<q*b.p;}
 bool operator==(Ratio b) const {return p*b.q==q*b.p;}
};
struct Edge{Mask pair;Ratio d;};
struct Cell{
 vector<Edge> edges;
 size_t live(Mask S,size_t i=0) const {
  while(i<edges.size() && (S&edges[i].pair)!=edges[i].pair) ++i;
  return i;
 }
 // Choose the endpoint whose removal raises the next minimum most.
 // Ties between pairs use increasing (x,y). Tied deletions remove x < y.
 bool solve(Mask S,size_t i=0)const{
   i=live(S,i);
#ifdef FREE_ORDER
   if(i==edges.size())return true;
   auto [p,d]=edges[i];
   if(d.p*(popcount(S)+1)<d.q)return false;
   return solve(S^(p&-p),i+1)||solve(S^(p^(p&-p)),i+1);
#else
   while(i<edges.size()){
    auto [p,d]=edges[i];
    if(d.p*(popcount(S)+1)<d.q)return false;
    Mask X=S^(p&-p),Y=S^(p^(p&-p));
    size_t x=live(X,i+1),y=live(Y,i+1);
    if(x==edges.size())return true; // singleton
    if(edges[x].d<edges[y].d){S=Y;i=y;}
    else{S=X;i=x;}
   }
   return true;
#endif
 }
};
struct Trial{Mask f;int c;Ratio d;};
struct Solver {
 int H;
 vector<Ratio> starts;
 vector<Cell> cells;
 array<vector<Trial>,64> trials;
 explicit Solver(int h):H(h){
  // Half-turn by reflection. Each cell has a constant lap for each v.
  set<Ratio> cuts;
  for(int v=1;v<=H;v++)for(int j=0;2*j<=v;j++)cuts.insert({j,v});
  starts.assign(cuts.begin(),cuts.end());
  for(auto [p,q]:starts){
   Cell c;
   for(int x=1;x<=H;x++)for(int y=x+1;y<=H;y++){
    int a=x*p/q,b=y*p/q;
    int d=min(x*(b+1)-y*a,y*(a+1)-x*b);
    c.edges.push_back({bit(x)|bit(y),{d,x+y}});
   }
   stable_sort(c.edges.begin(),c.edges.end(),[](Edge a,Edge b){return a.d<b.d;});
   cells.push_back(move(c));
  }
  // A cell maximum is at an intersection of two opposite boundaries.
  // Its denominator divides the sum of their speeds (possibly equal).
  // For each sampled time and clearance, f contains all speeds failing
  // that clearance. The height itself must be selected.
  vector<Trial> all;
  for(int q=2;q<=2*H;q++)for(int p=1;2*p<=q;p++){
   if(gcd(p,q)!=1)continue;
   int j=upper_bound(starts.begin(),starts.end(),Ratio{p,q})-starts.begin()-1;
   vector<pair<int,Mask>> ds;
   for(int v=1;v<=H;v++)ds.emplace_back(min(v*p%q,q-v*p%q),bit(v));
   sort(ds.begin(),ds.end());
   Mask f=0;int prev=0;
   for(auto [d,b]:ds){
    if(f&bit(H))break;
    if(d!=prev && d*(H+1)>=q)all.push_back({f,j,{d,q}});
    f|=b;prev=d;
   }
  }
  sort(all.begin(),all.end(),[](Trial a,Trial b){
   return a.d==b.d?popcount(a.f)<popcount(b.f):b.d<a.d;
  });
  for(int m=2;m<=H;m++)for(auto [f,c,d]:all)
   if(d.p*(m+1)>=d.q && H-popcount(f)>=m)trials[m].push_back({f,c,d});
 }
 // The first unblocked trial attains the best possible clearance.
 // Try every tied cell in case the deterministic deletion succeeds in some.
 bool works(Mask S)const{
  Ratio best={0,1};
  for(auto [f,c,d]:trials[popcount(S)]){
#ifndef ANY_CELL
   if(d<best)break;
#endif
   if(f&S)continue;
   if(!best.p)best=d;
#ifdef ALL_OPTIMA
   if(!cells[c].solve(S))return false;
#else
   if(cells[c].solve(S))return true;
#endif
  }
#ifdef ALL_OPTIMA
  return best.p!=0;
#else
  return false;
#endif
 }
};
int main(int argc,char**argv){
 if(argc!=3 && argc!=5)return 2;
 int lo=atoi(argv[1]),hi=atoi(argv[2]);
 Mask shard=argc==5?strtoull(argv[3],nullptr,10):0;
 Mask stride=argc==5?strtoull(argv[4],nullptr,10):1;
 if(lo<2 || hi>62 || lo>hi || stride==0 || shard>=stride || stride>bit(62))return 2;
 for(int h=lo;h<=hi;h++){
  auto start=chrono::steady_clock::now();
  Solver test(h);
  Mask count=0,failed=0;
  for(Mask a=1+shard;a<bit(h);a+=stride){
   Mask S=a|bit(h);
   ++count;
   if(test.works(S))continue;
   ++failed;
   cout<<"obstruction";
   for(int v=1;v<=h;v++)if(bit(v)&S)cout<<" "<<v;
   cout<<endl;
  }
  cerr<<h<<" "<<count<<" "<<failed<<" "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
  if(failed)break;
 }
}
