from fractions import Fraction as Q

# Positive-term atanh series arguments are 3/13 for log(8/5) and 1/3 for log(2).
log85 = 2*(Q(3,13)+Q(3,13)**3/3)
all_odd = Q(1,7)+Q(4,93)
first = Q(6,7)*log85-Q(13,7)*all_odd-Q(1,18)
L = 2*(Q(1,3)+Q(1,3)**3/3+Q(1,3)**5/5)-Q(1,2**32)
limited = Q(1,7)+Q(1,31)+Q(1,127)+Q(4,3*8191)
# The universal loss at 7 includes log(1+1/7), for which the cubic Taylor upper bound suffices.
mersenne_loss = 2*limited - Q(1,2*7**2)+Q(1,3*7**3)
nonmersenne_loss = Q(2,13*14)+Q(1,84)
gain = L-mersenne_loss-nonmersenne_loss
assert first>0 and gain>Q(5,16)
print('first margin:',first,'sharp lower:',gain,'sharp margin:',gain-Q(5,16))
