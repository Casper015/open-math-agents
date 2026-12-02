#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <cmath>
using u64=std::uint64_t;
u64 power(u64 b, unsigned e, u64 r) {
    u64 acc=1;
    for (;e;e/=2,b=(__uint128_t)b*b%r)
        if (e%2) acc=(__uint128_t)acc*b%r;
    return acc;
}
int main(int argc,char**argv) {
    unsigned cap=std::strtoul(argv[1],nullptr,10);
    unsigned maxp=std::sqrt(6000ULL*cap+1)+1;
    std::vector<bool> composite(maxp+1);
    std::vector<unsigned> primes;
    for (unsigned p=2;p<=maxp;p++) if (!composite[p]) {
        primes.push_back(p);
        if ((u64)p*p<=maxp)
            for(unsigned i=p*p;i<=maxp;i+=p) composite[i]=true;
    }
    for(int j=2;j<argc;j++){
        unsigned d=std::strtoul(argv[j],nullptr,10);
        std::vector<bool> bad(cap+1);
        for(unsigned p:primes) {
            if ((2*d)%p==0) continue;
            unsigned inv=power(2*d,p-2,p);
            for(unsigned k=p-inv;k<=cap;k+=p)
                if (2ULL*d*k+1!=p) bad[k]=true;
        }
        for(unsigned k=1;k<=cap;k++) if(!bad[k]) {
            u64 r=2ULL*d*k+1;
            if(power(5,d,r)==r-1)
                std::printf("%u %llu\n",d,(unsigned long long)r);
        }
        std::fflush(stdout);
    }
}
