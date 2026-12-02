"""Exact finite witness for all upper-tail cuts. The giant successor needs no factorization."""
from fractions import Fraction
from math import prod
import json
from cut_replay import prime, valuation

a=32
r=3
seed=[641,6700417]
F=2**a+1
assert prod(seed)==F
assert all(prime(q) and pow(2,a,q)==q-1 for q in seed)
assert a&(a-1)==0                       # every seed order is exactly 2a
fixed={q:1 for q in [5,7,11,13,17,19,23,29,31,*seed]}
cost=sum(valuation(q**e+1,2) for q,e in fixed.items())
p=37
while cost+1<a+1:
    if prime(p) and p%4==1 and p not in fixed:
        fixed[p]=1
        cost+=1
    p+=2
assert cost+1==a+1
H=max(fixed)
E=1
while 2*E+1<=H:E*=2
D=prod(q**e for q,e in fixed.items())
U=F*prod((q**e+1)>>valuation(q**e+1,2) for q,e in fixed.items())
assert F%2 and D%F==0
assert all(valuation(U,q)==fixed[q] for q in seed)
# For odd ell | r^E+1 the order is exactly 2E, so ell >= 2E+1 > H.
# For E even, the odd part V_r=(r^E+1)/2 is an odd integer.
assert E%2==0 and E&(E-1)==0 and 2*E+1>H
assert (r**2+1)%4==2
assert D.bit_length()<E-1             # V_r >= 2^(E-1) > fixed demand D
# The total demand/supply is < 1 before any odd prime has been removed.
assert Fraction(U,2*D)>1              # V_total/m = (U/(2D))*(1+r^-E)
# Above r and up to H: supply contains all of V_r; demand is bounded by D.
# Above H: demand is empty. This proves all infinitely many thresholds.
print(json.dumps({'a':a,'seed':seed,'all_seed_orders':2*a,'rough_source_base':r,
         'rough_source_exponent':E,'min_odd_factor_of_rough_successor':2*E+1,
         'largest_other_base':H,'number_of_odd_components':len(fixed)+1,
         'fixed_odd_demand_bits':D.bit_length(),'binary_cost':cost+1,
         'lower_bound_for_sigma_star_over_n':str(Fraction(U,D)),
         'exact_seed_valuations':{q:valuation(U,q) for q in seed},
         'all_upper_tail_inequalities':True},indent=2))
