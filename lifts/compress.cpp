#include "sites.hpp"
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
using namespace std;
using Wide=__uint128_t;
constexpr int p=53;
struct Line {string mask; int a,b;};
int main(int argc,char** argv){
    if(argc!=3) return 2;
    int h=atoi(argv[1]),t=atoi(argv[2]),j=h-t+1;
    auto offsets=sites(h,t);
    int q=(h==9 && t==4)?p:p*p;
    Wide m=1;
    for(int i=0;i<h;i++) m*=p;
    vector<Wide> w,d;
    Wide v=1,z=0;
    for(int i=0;i<j*53;i++){
        if(binary_search(offsets.begin(),offsets.end(),i)){w.push_back(v);d.push_back(z);}
        z=(z*(q+(int)53*53-j*53+i+1)+v)%q;
        v=(v*(j*53-i-1))%(m*q);
        v=(m*q-v)%(m*q);
    }
    vector<Line> lines;
    string s;
    while(cin>>s){
        Wide mask=0;
        for(char c:s)mask=16*mask+(c>='a'?c-'a'+10:c-'0');
        Wide value=0,diff=0;
        for(size_t i=0;i<w.size();i++) if((mask>>i)&1){value+=w[i];diff+=d[i];}
        if(value%m || (mask>>w.size())) return 3;
        lines.push_back({s,int(value/m%q),int(diff%q)});
    }
    vector<unsigned char> seen(q*q);
    int left=q*q,count=0;
    for(int need=q;need;need/=2) for(const auto &line:lines){
        if(!left) break;
        int n=0,a=line.a;
        for(int i=0;i<q;i++){
            n+=!seen[q*i+a];
            a+=line.b;if(a>=q)a-=q;
        }
        if(n<need) continue;
        left-=n;count++;
        cout<<h<<" "<<t<<" "<<line.mask<<"\n";
        a=line.a;
        for(int i=0;i<q;i++){
            seen[q*i+a]=1;
            a+=line.b;if(a>=q)a-=q;
        }
    }
    cerr<<h<<" "<<t<<" chosen "<<count<<" missing "<<left<<"\n";
    return left?4:0;
}
