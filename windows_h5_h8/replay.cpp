// Second arithmetic path: full-window products at concrete positive endpoints.
// This does not use either Taylor coefficients or the search tables.
#include <cstdint>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <stdexcept>
using namespace std;
using Z = __uint128_t; // Products < 53^22 < 2^127, sums < 56 * 53^13.
using U = uint64_t;
constexpr int p=53;
Z power(int n){
    Z x=1;
    while(n--) x*=p;
    return x;
}
int main(){
    ifstream input("witnesses.txt");
    map<pair<int,int>,vector<U>> groups;
    int a,b;
    U mask;
    while(input>>a>>b>>mask) groups[{a,b}].push_back(mask);
    if(!input.eof() || groups.size()!=9) return 2;
    vector<int> sites{0,5,16,18,35,41,48};
    map<int,set<int>> fibers;
    for(int bits=0;bits<128;++bits){
        int sum=0;
        for(int i=0;i<7;++i) if(bits>>i&1){
            int x=1;
            for(int j=1;j<=sites[i];++j) x=x*(p*p-p+j)%(p*p);
            sum+=x;
        }
        fibers[sum%p].insert(sum%(p*p));
    }
    int counts[3]={};
    for(auto &e:fibers){
        if(e.second.size()>2) return 3;
        ++counts[e.second.size()];
    }
    cout<<counts[1]<<" "<<counts[2]<<"\n";
    const int M=p*p*p*p;
    for(int r:{0,1}){
        vector<unsigned char> have(M),next;
        have[0]=1;
        int64_t w=1;
        for(int i=0;i<p;++i){
            if(i%2==r){
                next=have;
                for(int j=0;j<M;++j) if(have[j]) next[(j+w)%M]=1;
                have.swap(next);
            }
            w=w*(M-p+i+1)%M;
        }
        int count=0;
        for(int v:have) count+=v;
        cout<<(r?" ":"")<<count;
    }
    cout<<"\n";
    for(int key=6;key<=8;++key) for(int j=(key==6?0:2);j<=(key==6?1:key-3);++j){
        auto &masks=groups.at({key,j});
        for(int h=(key==6?5:key);h<=key;++h){
            int rows=key==6?h:h-2;
            vector<int> indices;
            for(int i=0;i<rows*p;++i){
                int q=rows-i/p, y=i%p;
                bool selected=false;
                if(key==6) selected=(q==2 || q==3) && ((i-(rows-3)*p)%2==j);
                if(key==7) selected=(q==j && y<50);
                if(key==8) selected=(q==j && (j!=2 || y<45)) ||
                    (q==1 && ((j==2 && y>=27 && y<=37) ||
                    (j!=2 && y>=38 && (y-38)/3==j-3)));
                if(selected) indices.push_back(i);
            }
            if(indices.size()!=size_t(key==6?53:key==7?50:56)) return 4;
            cout<<h<<" "<<j<<" "<<masks.size();
            int base=key==6?rows-1+4:rows-j+h;
            const Z step=power(base);
            const Z modulus=power(rows-1+h);
            const int size=h==6?p*p:p;
            for(int u=0;u<p;++u){
                Z E=(u==0?p:u)*power(h),x=1;
                vector<Z> weight;
                for(int i=0;i<rows*p;++i){
                    weight.push_back(x);
                    x=x*(E-rows*p+i+1)%modulus;
                }
                set<int> got;
                for(U t:masks){
                    if(t>>indices.size()) return 5;
                    Z s=0;
                    while(t){
                        s+=weight[indices[__builtin_ctzll(t)]];
                        t&=t-1;
                    }
                    if(s%step) return 6;
                    got.insert(int((s/step)%size));
                }
                cout<<" "<<got.size();
            }
            cout<<"\n";
        }
    }
}
