#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Z=__uint128_t;
constexpr int p=53;
struct Mask { string code; Z value; int top=0, step=0; };
using Key=pair<int,int>;
int main(){
    map<Key,vector<Mask>> blocks;
    ifstream input("masks.txt");
    int h,t;string s;
    while(input>>h>>t>>s){
        Z v=0;
        for(char b:s) v=16*v+(b>'9'?b-'a'+10:b-'0');
        blocks[{h,t}].push_back({s,v});
    }
    if(blocks.size()!=6) return 1;
    for(int H:{9,10}){
        int R=H-3;
        map<int,vector<int>> groups;
        for(int i=0;i<R*p;i++){
            int r=R-i/p, x=i%p;
            if((r==R||r==1) && x<27) continue;
            if(r>=2 && r<=R-4 && x<8) continue;
            if(r==1 && x>=(H==9?47:52)) continue;
            int k;
            if(H==10) k=4+2*(groups[4].size()==100)+2*(groups[6].size()==100);
            else if(r==6 || (r==5 && x<23) || (r==4 && x<20) || (r==3 && x<11)) k=4;
            else if(r>=4 || (r==3 && x<33)) k=5;
            else k=7;
            groups[k].push_back(i);
        }
        Z m=1;
        for(int i=0;i<H;i++) m*=p;
        for(const auto &[T,indices]:groups){
            auto &masks=blocks.at({H,T});
            int q=H==9 && T==4?p:p*p;
            int j=R-indices.front()/p;
            if(H-(j-1)!=T) return 2;
            for(int u=0;u<q;u++){
                // Positive endpoint representative. Work from the actual row start.
                Z E=m*(q+u), mod=m*q, product=1;
                vector<Z> weight;
                size_t next=0;
                for(int i=(R-j)*p;i<=indices.back();i++){
                    if(i==indices[next]){weight.push_back(product);next++;}
                    Z a=(E-R*p+i+1)%mod;
                    // E may exceed 64 bits. Split the multiplier at 32 bits.
                    product=(product*uint32_t(a)+((product*(a>>32)%mod)<<32))%mod;
                }
                vector<array<Z,256>> tables((weight.size()+7)/8);
                for(size_t i=0;i<weight.size();i++){
                    auto &v=tables[i/8];
                    int b=1<<(i%8);
                    for(int l=0;l<b;l++) v[b+l]=v[l]+weight[i];
                }
                vector<bool> seen(q);
                for(auto &item:masks){
                    Z value=0,v=item.value;
                    if(v>>indices.size()) return 3;
                    for(const auto &table:tables){ value+=table[v&255]; v>>=8; }
                    if(value%m) return 4;
                    int d=value/m%q;
                    seen[d]=true;
                    if(u==0) item.top=d;
                    if(u==1) item.step=(q+d-item.top)%q;
                    if(d!=(item.top+u*item.step)%q) return 5;
                }
                if(count(seen.begin(),seen.end(),true)!=q) return 6;
            }
            for(const auto &item:masks){
                auto pos=item.code.find_first_not_of('0');
                string hex=pos==string::npos?"0":item.code.substr(pos);
                cout<<H<<" "<<T<<" "<<hex<<" "<<item.top<<" "<<item.step<<"\n";
            }
            cout<<"full "<<H<<" "<<T<<" "<<indices.size()<<" "<<q<<" "<<q<<"\n";
        }
    }
}
