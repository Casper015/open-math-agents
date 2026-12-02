from close import pf,prime,closure,setup,merge,mand
from math import isqrt
from itertools import count
from time import monotonic
from pathlib import Path
import re
p=next(Path('work/oma/reductions').glob('Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R3.H1.R1.H2.R1.lean'))
ds=[853]+list(map(int,re.findall(r'\d+',p.read_text().split('private def remainingExponents : List ℕ := [')[1].split(']')[0])))
A,D=setup(mand)
for d in ds:
 for k in range(1,15000):
  r=2*d*k+1
  if pow(5,d,r)!=r-1 or not prime(r):continue
  print(d,r,'->',pf(r+1),'closure',merge(A,D,closure(r)) is not None,flush=True)
