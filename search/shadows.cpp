// Test all shadows with a hitting-set filter and exact integer intervals.
// g++ -std=c++20 -O3 shadows.cpp -o shadows
// ./shadows lowHeight highHeight
#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>
using namespace std;
using Int=__int128_t;
using Mask=uint64_t;
using Interval=pair<Int,Int>;
Mask bit(int v){return Mask(1)<<(v-1);}
int first(Mask s){return countr_zero(s)+1;}
struct Test{
    int H,N;
    Int L,Q;
    uint64_t nodes=0,leaves=0,fail=0;
    vector<Mask> clauses;
    explicit Test(int h):H(h),L(1){
        // Even L allows half-turn starts. L is divisible by every speed.
        // At h<=63, L<2^92, Q<=64 L, and x*Q<2^104.
        for(int i=1;i<=H;i++)L=L*(i/gcd(i,int(L%i)));
        L*=2;
    }
    void start(Int t){
        // Speed H crosses phase H*t/Q. An arc of length 1/N in one
        // half turn and its reflection already supply 2/N of shadow.
        Int phase=(t*H)%Q;
        Int delta=(phase%(Q/2)+L<=Q/2?L:2*L)/H;
        Mask c=0;
        for(int w=1;w<H;w++){
            Int r=t*w%Q;
            if(r<L || r+delta*w>Q-L)c|=bit(w);
        }
        clauses.push_back(c);
    }
    void make_clauses(){
        clauses.clear();
        Q=N*L;
        for(int w=1;w<H;w++)
            for(int j=0;j<w;j++)start((N*j+1)*(L/w));
        for(int j=0;j<2*H;j++)start(j*(Q/(2*H)));
        sort(clauses.begin(),clauses.end(),[](Mask a,Mask b){
            return popcount(a)!=popcount(b)?popcount(a)<popcount(b):a<b;
        });
        clauses.erase(unique(clauses.begin(),clauses.end()),clauses.end());
        vector<Mask> reduced;
        for(Mask c:clauses){
            bool keep=true;
            for(Mask d:reduced)if(!(d&~c)){keep=false;break;}
            if(keep)reduced.push_back(c);
        }
        clauses.swap(reduced);
    }
    Int length(Mask S,int x) const {
        vector<Interval> intervals{{0,Q}},out;
        for(Mask R=S^bit(x);R;R&=R-1){
            int w=first(R);
            Int span=Q/w,margin=L/w;
            out.clear();
            for(auto [a,b]:intervals){
                for(Int c=(a/span)*span;c<=b;c+=span){
                    Int left=max(a,c+margin),right=min(b,c+span-margin);
                    // Isolated points have zero projected length.
                    if(left<right)out.emplace_back(left,right);
                }
            }
            out.swap(intervals);
            if(intervals.empty())return 0;
        }
        out.clear();
        for(auto [a,b]:intervals){
            if(x*(b-a)>=Q)return Q;
            Int u=x*a%Q,v=u+x*(b-a);
            out.emplace_back(u,min(v,Q));
            if(v>Q)out.emplace_back(0,v-Q);
        }
        sort(out.begin(),out.end());
        Int total=0,tail=0;
        for(auto [a,b]:out){
            total+=max(Int(0),b-max(a,tail));
            tail=max(tail,b);
        }
        return total;
    }
    void test(Mask chosen){
        ++leaves;
        Mask S=chosen|bit(H);
        if(length(S,H)>=2*L)return;
        ++fail;
        int alt=0;
        for(int v=H-1;v>0;--v)if((S&bit(v)) && length(S,v)>=2*L){alt=v;break;}
        cout<<(alt?"largest-fails":"ALL-FAIL")<<" "<<alt;
        for(Mask R=S;R;R&=R-1)cout<<" "<<first(R);
        cout<<endl;
    }
    void search(Mask chosen,Mask avail,int left){
        ++nodes;
        if(left>popcount(avail))return;
        Mask pack=0,branch=0;
        int width=64,used=0;
        for(Mask c:clauses){
            if(c&chosen)continue;
            Mask d=c&avail;
            if(!d)return;
            if(!(d&pack)){
                pack|=d;
                if(++used>left)return;
            }
            if(popcount(d)<width){width=popcount(d);branch=d;}
        }
        if(!left){test(chosen);return;}
        if(!branch)branch=avail;
        while(branch){
            Mask b=branch&-branch;branch^=b;avail^=b;
            search(chosen|b,avail,left-1);
        }
    }
    void run(){
        for(N=3;N<=H+1;N++){
            make_clauses();
            search(0,bit(H)-1,N-2);
        }
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 2;
    int lo=atoi(argv[1]),hi=atoi(argv[2]);
    if(lo<2 || hi>63 || lo>hi)return 2;
    for(int h=lo;h<=hi;h++){
        auto start=chrono::steady_clock::now();
        Test t(h);
        t.run();
        cerr<<h<<" "<<bit(h)-1<<" "<<t.nodes<<" "<<t.leaves<<" "<<t.fail<<" "
            <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    }
}
