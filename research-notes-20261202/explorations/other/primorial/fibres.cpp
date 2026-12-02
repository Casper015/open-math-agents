// Complete inverse search with a cutoff on the greatest emitted prime.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

using Int = int64_t;
using Wide = __int128_t;
const std::vector<Int> primes{2,3,5,7,11,13,17,19,23,29,31,37,41};
std::vector<Int> weight;
std::vector<int> trial;
std::vector<int> small_deriv;
Int fibres, admissible, candidates, hits, counterexamples;

void setup() {
    Int w = 1;
    for (Int p : primes) {
        weight.push_back(w);
        w *= p;
    }
    const int limit = 1 << 20;
    std::vector<int> first(limit);
    small_deriv.resize(limit);
    for (int k = 2; k < limit; ++k) {
        if (!first[k]) {
            first[k] = k;
            trial.push_back(k);
            if (Int(k)*k < limit)
                for (int j=k*k; j<limit; j+=k)
                    if (!first[j]) first[j]=k;
        }
        int p=first[k], h=k/p;
        small_deriv[k] = h + p*small_deriv[h];
    }
}

Int inverse(Int a, Int mod) {
    Int r=mod, s=a%mod;
    Wide x=0, y=1;
    while (s) {
        Int q=r/s, rem=r%s;
        Wide z=x-q*y;
        r=s; s=rem; x=y; y=z;
    }
    assert(r==1);
    return (x%mod+mod)%mod;
}

// Derivative of a known product F times an unresolved cofactor.
bool matches(Int m, Int wanted) {
    Int rem=m, known=0;
    for (int p : trial) {
        if (rem < Int(small_deriv.size()))
            return known + (m/rem)*small_deriv[rem] == wanted;
        if (Int(p)*p>rem)
            return known + m/rem == wanted;
        // All remaining prime factors are at least p. Their multiplicity is
        // at most floor(log2(rem)), so this is a safe overestimate.
        if (p>=31 && (wanted-known)*Wide(p) > Wide(m)*(63-__builtin_clzll(rem)))
            return false;
        if (rem%p) continue;
        if (m/p%p != wanted%p) return false;
        do {
            rem/=p;
            known+=m/p;
        } while (rem%p==0);
        if (known>wanted) return false;
    }
    std::abort(); // trial table is longer than sqrt of every supported m.
}

void test(Int d, Int dp, Int T, Int rad, Int bound) {
    ++fibres;
    Int g=d/rad;
    if (T%g || dp>T) return;
    ++admissible;
    Int h=dp/g, G=T/g;
    Int m=Wide(G)*inverse(h,rad)%rad;
    if (!m) m=rad;
    const Int cap=std::min(bound/d,T/dp);
    for (; m<=cap; m+=rad) {
        ++candidates;
        Int wanted=(G-h*m)/rad;
        if (!matches(m,wanted)) continue;
        Int n=d*m;
        ++hits;
        bool bad=std::gcd(n,T)>1;
        counterexamples+=bad;
        std::cout << "hit n=" << n << " d=" << d << " T=" << T
                  << " nonsquarefree=" << bad << '\n';
    }
}

void extend(int idx, int top, Int d, Int dp, Int T, Int rad, Int bound) {
    if (idx==top) {
        test(d,dp,T,rad,bound);
        return;
    }
    Int p=primes[idx];
    extend(idx+1,top,d,dp,T,rad,bound);
    for (int b=1; b<p && d<=bound/p; ++b) {
        dp=dp*p+d;
        d*=p;
        T+=weight[idx];
        extend(idx+1,top,d,dp,T,rad*p,bound);
    }
}

int main(int argc, char** argv) {
    int cutoff=argc>1 ? std::atoi(argv[1]) : 29;
    Int nmax=argc>2 ? std::atoll(argv[2]) : 200560490130LL;
    assert(cutoff>=2 && cutoff<=41 && nmax>=2 && nmax<=1000000000000LL);
    setup();
    for (int i=0;i<int(primes.size()) && primes[i]<=cutoff;++i) {
        Int q=primes[i], bound=std::min(nmax,q*weight[i]), d=1, dp=0;
        for (int b=1;b<q && d<=bound/q;++b) {
            dp=dp*q+d;
            d*=q;
            extend(0,i,d,dp,b*weight[i],q,bound);
        }
        std::cout << "through " << q << " bound=" << bound << " fibres=" << fibres
                  << " admissible=" << admissible << " cofactor-tests=" << candidates
                  << " hits=" << hits << " nonsquarefree=" << counterexamples << std::endl;
    }
}
