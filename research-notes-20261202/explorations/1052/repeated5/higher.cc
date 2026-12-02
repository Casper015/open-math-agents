#include <cstdint>
#include <cstdio>
using u128 = __uint128_t;
u128 mul(u128 a,u128 b,u128 m) {
    if (m < (u128(1)<<64)) return a*b%m;
    u128 r=0;
    while(b) {if(b&1)r=(r+a)%m; a=(a+a)%m; b/=2;}
    return r;
}
u128 pm(u128 b,u128 n,u128 m) {
    u128 s=1;
    for(;n;n/=2,b=mul(b,b,m)) if(n&1)s=mul(s,b,m);
    return s;
}
int main(){
    u128 d=853;
    for(unsigned j=2;j<=4;j++) {
        d*=853;
        for(unsigned k=1;k<=500000;k++){
            u128 r=2*k*d+1;
            if(pm(5,d,r)==r-1) std::printf("%u %u %llu\n",j,k,(unsigned long long)r);
        }
        std::fflush(stdout);
    }
}
