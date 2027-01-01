// Exact tests of deletion and restoration for positive integer speeds.
// Usage: ./deletions low high [max_m [choices [min_m]]]
// choices = 1 for largest only, 2 for two largest. 1 <= high <= 128.
#include <algorithm>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Mask = __uint128_t;
string decimal(Mask val) {
    if (val<10) return string(1,char(48+val));
    return decimal(val/10)+char(48+val%10);
}
int bits(Mask x) {return __builtin_popcountll(x)+__builtin_popcountll(x>>64);}
using List = vector<Mask>;
Mask bit(int v) { return Mask(1) << (v-1); }
Mask lowbits(int n) { return n==128 ? ~Mask(0) : (Mask(1)<<n)-1; }
Mask least(Mask a) { return a & -a; }
int first(Mask a) { return uint64_t(a) ? __builtin_ctzll(a)+1 : __builtin_ctzll(a>>64)+65; }
template<class F> void each(Mask a, F f) {
    while(a) { f(first(a)); a &= a-1; }
}
long long nodes, leaves, failures;
int A,B,m,choices;
// Check 1/n <= {w*p/q} <= 1-1/n.
bool clear(int n, int w, int p, int q) {
    int r=(w*p)%q;
    return n*r >= q && n*(q-r) >= q;
}
// w at time p/q must be clear at radius 1/m, and w at time h/d
// must be clear at radius 1/(m+1) in the same lap.
bool slide(int w,int p,int q,int h,int d) {
    int n=m+1;
    int r=w*h-d*(w*p/q);
    return clear(m,w,p,q) && n*r>=d && n*(d-r)>=d;
}
// Each successful pair (p/q,h/d) gives a clause: to prevent this witness
// the remaining low speeds must include at least one bit from the mask.
void constraints(List &out,int x,int y) {
    int n=m+1;
    for(int z=1;z<=B;z++) {
        int v=(z==B ? y : z);
        int q=m*v;
        for(int p=1;p<q;p+=m) {
            if(!clear(m,y,p,q)) continue;
            auto add=[&](int h,int d) {
                if(!slide(y,p,q,h,d)) return;
                Mask c=0;
                for(int w=1;w<B;w++) if(!slide(w,p,q,h,d)) c|=bit(w);
                out.push_back(c);
            };
            if(clear(n,x,p,q)) add(p,q);
            else {
                int k=(2*p*x+q)/(2*q);
                add(n*k-1,n*x);
                add(n*k+1,n*x);
            }
        }
    }
}
bool ordinary(const vector<int>& V) {
    const int n=m+1;
    for(int v:V) for(int p=1;p<n*v;p+=n) {
        if(all_of(V.begin(),V.end(),[&](int w){return clear(n,w,p,n*v);}))return true;
    }
    return false;
}
void found(Mask chosen) {
    ++leaves;
    vector<int> V;
    each(chosen,[&](int w){V.push_back(w);});
    V.push_back(B); V.push_back(A);
    assert((int)V.size()==m);
    bool ok=ordinary(V);
    if(!ok) ++failures;
    cout<<(ok ? "obstruction" : "LRC-FAIL");
    for(int v:V) cout<<" "<<v;
    cout<<endl;
}
void complete(Mask chosen,Mask avail,int left) {
    if(!left) {found(chosen);return;}
    while(bits(avail)>=left) {
        Mask b=least(avail); avail^=b;
        complete(chosen|b,avail,left-1);
    }
}
void search(const List &cs,Mask chosen,Mask avail,int left) {
    ++nodes;
    if(left>bits(avail)) return;
    Mask branch=0, pack=0;
    int width=100,used=0;
    for(Mask c:cs) {
        if(c&chosen)continue;
        Mask d=c&avail;
        if(!d)return;
        if((d&pack)==0) {
            pack|=d;
            if(++used>left)return;
        }
        int t=bits(d);
        if(t<width){width=t;branch=d;}
    }
    if(!branch){complete(chosen,avail,left);return;}
    // Disjoint cases according to the first chosen bit in this clause.
    while(branch) {
        Mask b=least(branch); branch^=b; avail^=b;
        search(cs,chosen|b,avail,left-1);
    }
}
void process(){
    List cs;
    constraints(cs,A,B);
    if(choices==2)constraints(cs,B,A);
    sort(cs.begin(),cs.end(),[](Mask x,Mask y){
        return bits(x)!=bits(y) ? bits(x)<bits(y) : x<y;
    });
    cs.erase(unique(cs.begin(),cs.end()),cs.end());
    List reduced;
    for(Mask c:cs) {
        bool redundant=false;
        for(Mask d:reduced) if(!(d&~c)){ redundant=true; break; }
        if(!redundant)reduced.push_back(c);
    }
    search(reduced,0,lowbits(B-1),m-2);
}
int main(int argc,char**argv) {
    if(argc<3)return 2;
    int lo=atoi(argv[1]),hi=atoi(argv[2]),maxm=argc>3?atoi(argv[3]):hi;
    choices=argc>4?atoi(argv[4]):2;
    int minm=argc>5?atoi(argv[5]):2;
    if(lo<2 || hi<lo || hi>128 || minm<2 || choices<1 || choices>2) return 2;
    for(A=lo;A<=hi;A++){
        const auto start=chrono::steady_clock::now();
        nodes=leaves=failures=0;
        Mask total=0;
        for(B=1;B<A;B++){
            Mask count=1;
            for(m=2;m<=min(B+1,maxm);m++) {
                if(m>=minm) {total+=count;process();}
                int g=gcd(B-m+1,m-1);
                count=(count/((m-1)/g))*((B-m+1)/g);
            }
        }
        auto sec=chrono::duration<double>(chrono::steady_clock::now()-start).count();
        cerr<<A<<" "<<decimal(total)<<" "<<nodes<<" "<<leaves<<" "<<failures<<" "<<sec<<endl;
        if(failures)return 1;
    }
}
