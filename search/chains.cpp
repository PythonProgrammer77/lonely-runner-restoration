// Search for mutually compatible lonely times along a deletion ordering.
// g++ -std=c++20 -O3 -march=native chains.cpp -o chains
// ./chains minHeight maxHeight [shard shardCount]
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using Mask=uint64_t;
Mask bit(int v){return Mask(1)<<(v-1);}
struct Edge {
    Mask pair;
    int cost;
};
struct Cell {
    vector<Edge> edges;
    unordered_set<Mask> bad;
    // i is moved forward past edges already absent in this subset.
    bool solve(Mask S, size_t i=0) {
        while(i<edges.size() && (edges[i].pair & S)!=edges[i].pair) ++i;
        if(i==edges.size()) return true;
        auto [p,c]=edges[i];
        if(c>popcount(S)) return false;
        if(bad.contains(S)) return false;
        Mask l=p & -p;
        if(solve(S^(p^l),i+1) || solve(S^l,i+1)) return true;
        if(bad.size()<250000) bad.insert(S);
        return false;
    }
};
struct Trial {
    Mask forbidden;
    int cell;
};
struct Ratio {
    int p,q;
    bool operator<(Ratio b) const {return p*b.q<q*b.p;}
};
struct Solver {
    int H;
    vector<Ratio> starts;
    vector<Cell> cells;
    array<vector<Trial>,64> trials;
    explicit Solver(int height):H(height) {
        // All unit laps are constant between consecutive breakpoints.
        set<Ratio> cuts;
        for(int v=1;v<=H;v++)
            for(int j=0;2*j<=v;j++) cuts.insert({j,v});
        starts.assign(cuts.begin(),cuts.end());
        for(auto [p,q]:starts) {
            Cell cell;
            for(int x=1;x<=H;x++) for(int y=x+1;y<=H;y++) {
                int a=x*p/q,b=y*p/q;
                int d=min(x*(b+1)-y*a, y*(a+1)-x*b);
                // d/(x+y) is the largest radius for these two laps.
                // Require d/(x+y) >= 1/(m+1), i.e. m >= floor((x+y-1)/d).
                int cost=(x+y-1)/d;
                if(cost>1) cell.edges.push_back({bit(x)|bit(y),cost});
            }
            sort(cell.edges.begin(),cell.edges.end(),[](Edge a, Edge b){
                return a.cost!=b.cost ? a.cost>b.cost : a.pair>b.pair;
            });
            cells.push_back(move(cell));
        }
        // The best radius in any chosen set of laps is achieved at a time
        // with denominator x+y <= 2H (x=y is allowed). Reflection suffices.
        for(int m=2;m<=H;m++){
            vector<int> best(cells.size(),H+1);
            vector<Mask> masks(cells.size());
            for(int q=2;q<=2*H;q++)for(int p=1;2*p<=q;p++){
                if(gcd(p,q)!=1) continue;
                Mask f=0;
                for(int v=1;v<=H;v++) {
                    int a=v*p%q;
                    if((m+1)*min(a,q-a)<q) f|=bit(v);
                }
                if((f&bit(H)) || H-popcount(f)<m) continue;
                int j=int(upper_bound(starts.begin(),starts.end(),Ratio{p,q})-starts.begin())-1;
                // One sample per global cell is enough for the fast path.
                // The fallback below checks every global cell directly.
                if(popcount(f)<best[j]) best[j]=popcount(f),masks[j]=f;
            }
            for(size_t j=0;j<cells.size();j++) if(best[j]<=H)
                trials[m].push_back({masks[j],int(j)});
            sort(trials[m].begin(),trials[m].end(),[](Trial a, Trial b){
                return popcount(a.forbidden)<popcount(b.forbidden);
            });
        }
    }
    bool works(Mask S){
        int m=popcount(S);
        for(auto [f,j]:trials[m]) if(!(S&f) && cells[j].solve(S))return true;
        for(auto &cell:cells) if(cell.solve(S))return true;
        return false;
    }
};
int main(int argc,char**argv){
    if(argc!=3 && argc!=5)return 2;
    int lo=atoi(argv[1]),hi=atoi(argv[2]);
    uint64_t shard=argc==5?strtoull(argv[3],nullptr,10):0;
    uint64_t stride=argc==5?strtoull(argv[4],nullptr,10):1;
    if(lo<2 || hi>62 || lo>hi || stride==0 || shard>=stride || stride>bit(62))return 2;
    for(int h=lo;h<=hi;h++) {
        auto start=chrono::steady_clock::now();
        Solver test(h);
        uint64_t count=0,failed=0;
        for(Mask a=1+shard;a<bit(h);a+=stride) {
            Mask S=a|bit(h);
            ++count;
            if(!test.works(S)) {
                ++failed;
                cout<<"chain obstruction";
                for(int v=1;v<=h;v++)if(bit(v)&S)cout<<" "<<v;
                cout<<endl;
            }
        }
        cerr<<h<<" "<<count<<" "<<failed<<" "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    }
}
