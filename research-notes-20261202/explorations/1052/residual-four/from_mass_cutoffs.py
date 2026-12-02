"""Certified consequences of the separately audited tail inputs; this file does not assume a<76.

Write the four sorted residual primes p<q<r<s. The conditional calculation uses:
   a>=24, 1/q+1/r+1/s >= (1-7/2^24)/17, 1/r+1/s > 1/1200, 1/s > 1/4096.
All offseed primes are residual. The offseed bound is a<=1+2 sum v2(p+1).
"""
from math import isqrt
import json
from pathlib import Path

def cost(p):
    return ((p+1)&-(p+1)).bit_length()-1

def main():
    if not __debug__:raise RuntimeError('enable assertions')
    primes=[p for p in range(3,4096,2) if all(p%d for d in range(3,isqrt(p)+1,2))]
    top=sorted(map(cost,primes),reverse=True)[:4]
    best=-1;witness=None
    passed=0
    for j,q in enumerate(primes):
        if j==0:continue
        # D1 <= 3/q bounds q even before r and s have been fixed.
        if 3*17*2**24 < (2**24-7)*q:break
        p=max(primes[:j],key=cost)
        for h in range(j+1,len(primes)):
            r=primes[h]
            if r>=2400:break
            for s in primes[h+1:]:
                if 1200*(r+s)<=r*s:break
                if 17*2**24*(r*s+q*s+q*r)<(2**24-7)*q*r*s:break
                passed+=1
                val=cost(p)+cost(q)+cost(r)+cost(s)
                if val>best:
                    best=val;witness=(p,q,r,s)
    result={'binary_exponent_threshold':24,'D3_only_top4_costs':top,'D3_only_upper_a':1+2*sum(top),
            'all_three_cuts_max_cost':best,'attaining_tuple_in_relaxation':witness,
            'admissible_qrs_triples':passed,'all_three_cuts_upper_a':1+2*best}
    Path(__file__).with_name('from-mass-cutoffs.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result)
if __name__=='__main__':main()
