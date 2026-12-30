#pragma once
#include <vector>

std::vector<int> sites(int h,int t) {
    std::vector<int> v;
    int j=h-t+1;
    auto put=[&](int row,int a,int end){for(int i=a;i<end;i++) v.push_back((j-row)*53+i);};
    if(h==9 && t==4){put(6,27,53);put(5,0,23);put(4,0,20);put(3,0,11);}
    if(h==9 && t==5){put(5,23,53);put(4,20,53);put(3,11,33);}
    if(h==9 && t==7){put(3,33,53);put(2,8,53);put(1,27,47);}
    if(h==10 && t==4){put(7,27,53);put(6,0,53);put(5,0,21);}
    if(h==10 && t==6){put(5,21,53);put(4,0,53);put(3,8,23);}
    if(h==10 && t==8){put(3,23,53);put(2,8,53);put(1,27,52);}
    return v;
}
