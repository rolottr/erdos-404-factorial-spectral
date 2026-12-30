#include "sites.hpp"
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
#include <algorithm>
#include <cstdint>
using namespace std;
using U=uint64_t;
using Wide=__uint128_t;
constexpr U p=53, high=22164361129ULL;
struct Part {U sum; uint32_t mask;};
struct List {
    vector<Part> entries;
    vector<int> at;
    List(const vector<U>& w,int start,U low) : at(low+1) {
        vector<U> sums{0};
        size_t limit=min(U(1)<<((w.size()-start+3)/4),U(19000000));
        sums.reserve(limit);
        for (size_t i=start; i<w.size(); i+=4) {
            size_t n=sums.size();
            for(size_t t=0;t<n && sums.size()<limit;t++)
                sums.push_back((sums[t]+w[i])%(high*low));
        }
        for(U s:sums) at[s%low+1]++;
        partial_sum(at.begin(),at.end(),at.begin());
        entries.resize(sums.size());
        for(uint32_t t=0;t<sums.size();t++) {
            U s=sums[t];
            entries[--at[s%low+1]]={s/low,t};
        }
        for(size_t i=0;i<low;i++) at[i]=at[i+1];
        at[low]=entries.size();
    }
};
template<class Op> void pairs(const List& a,const List& b,U low, Op op) {
    for(U r=0;r<low;r++){
        U rr=r?low-r:0;
        for(int i=a.at[r];i<a.at[r+1];i++) for(int j=b.at[rr];j<b.at[rr+1];j++) {
            Part x=a.entries[i],y=b.entries[j];
            U s=x.sum+y.sum+(r!=0);
            op(s>=high?s-high:s,x.mask,y.mask);
        }
    }
}
struct Half {U sum; uint32_t x,y,link;};
uint32_t bucket(U x){return (x*11400714819323198485ULL)>>38;}
int main(int argc,char** argv) {
    if(argc!=3) return 2;
    int h=atoi(argv[1]),t=atoi(argv[2]),j=h-t+1;
    auto pos=sites(h,t);
    if(pos.empty()) return 2;
    U low=h==9?p*p*p:p*p*p*p, m=high*low;
    vector<U> w; U z=1;
    for(int i=0;i<j*53;i++){
        if(binary_search(pos.begin(),pos.end(),i)) w.push_back(z);
        z=Wide(z)*(m-j*53+i+1)%m;
    }
    List a(w,0,low), b(w,1,low), c(w,2,low), d(w,3,low);
    vector<uint32_t> head(1<<26);
    vector<Half> pool;
    pool.reserve(55000000);
    pairs(a,b,low,[&](U x,uint32_t l,uint32_t r){
        auto &link=head[bucket(x)];
        pool.push_back({x,l,r,link});
        link=pool.size();
    });
    int matches=0;
    pairs(c,d,low,[&](U y,uint32_t l,uint32_t r){
        U x=y?high-y:0;
        for(auto at=head[bucket(x)];at;){
            auto item=pool[at-1]; at=item.link;
            if(item.sum!=x) continue;
            uint32_t bits[4]={item.x,item.y,l,r};
            Wide mask=0; U sum=0;
            for(size_t i=0;i<w.size();i++) if((bits[i%4]>>(i/4))&1) {
                mask|=Wide(1)<<i;
                sum=(sum+w[i])%m;
            }
            if(sum) exit(3);
            cout<<hex<<U(mask>>64);
            cout.width(16);cout.fill('0');cout<<U(mask)<<"\n";
            matches++;
        }
    });
    cerr<<h<<" "<<t<<": "<<pool.size()<<" left, "<<matches<<" matches\n";
    return 0;
}
