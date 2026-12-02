"""Generate a self-contained Lean certificate for the 139 branch at cutoff 200000."""
import ast, re, sys, textwrap
from pathlib import Path
from fractions import Fraction as F
from math import prod
sys.dont_write_bytecode=True
from core import Sieve,core,oddfactors,weight
from tables import pr,spf
s=Path(__file__).resolve().parent
old=next((s.parents[1]/'round2/erdos/ready').glob('*.lean')).read_text()
N=200000
# All numeric claims use integers (kernel decide). Discover a sparse initial universe
# without squarefreeness so that smoothCover needs only the unique suppliers of 3,5,7.
fixed={3:5,5:139,7:139}
U=[]
for p,fs in pr:
 if p>=N:break
 if all(q in U and fixed.get(q,p)==p for q in fs): U.append(p)
allowed=[2,17]+[p for p in U if p not in fixed]
vals=[v for v in range(1,N+1) if all(q in allowed for q in oddfactors(v))]
fac=[0 if v<=2 or v-1 in U else spf[v-1] for v in vals]
assert all(v<=2 or v-1 in U or 1<c<v-1 and (v-1)%c==0 for v,c in zip(vals,fac))
def pp(a):return '\n    '.join(textwrap.wrap(str(a),width=110,break_long_words=False))
out=old[:old.index('private def omit31after')].replace('OMA.PrimeSupport139','OMA.Surviving139')
a=out.index('/-!');b=out.index('-/',a)
out=out[:a]+'''/-! Consequences for the surviving 139 branch. The parent gives the five
required simple divisors. If 277 is absent, the Euler-product identity forces
both 541 and 577. The cutoff 200000 is on finite certificate work only; the
chain estimate covers all larger primes. Adapted from the checked 139-branch
H1 proof, including its 17-adic tail and supplier rules. -/'''+out[b+2:]
def chg(name,L):
 global out
 out=re.sub(r'(private def '+name+r' : List ℕ :=\s*)\[[^\]]*\]',lambda m:m[1]+pp(L),out,count=1,flags=re.S)
for name,L in [('universe139',U),('multipliers',allowed),('smoothValues',vals),('properFactors',fac)]:chg(name,L)
# Replace old cutoff-specific constants without cascading replacements.
oldseed=(1+F(1,2**20))*(1+F(1,17**4))*F(100001,99997)**5*F(17**5,17**5-5)
newseed=(1+F(1,2**20))*(1+F(1,17**4))*F(N+1,N-3)**5*F(17**5,17**5-5)
trans={100000:N,100001:N+1,99999:N-1,oldseed.numerator:newseed.numerator,oldseed.denominator:newseed.denominator}
out=re.sub(r'(?<![0-9])(?:'+ '|'.join(str(x) for x in trans)+r')(?![0-9])',lambda m:str(trans[int(m[0])]),out)
primes=set()
certparts=[];labels=[];numeric=[]
sieve=Sieve(N)
def step(yes,no,label,pad):
 V=sieve.allowed(yes,no)
 hi=weight(V)*newseed*F(N+1,N-1)**len(V)
 if hi>=2:
  x=min(V-yes)
  left=step(yes|{x},no,label+'Y'+str(x),pad+'  ')
  right=step(yes,no|{x},label+'N'+str(x),pad+'  ')
  return pad+f'by_cases h{x} : {x} ∈ P\n'+left.replace(pad+'  ',pad+'· ',1)+right.replace(pad+'  ',pad+'· ',1)
 rows=[];Y=set();B=set()
 for p in U:
  if p in V or p in no:
   if p in no:B.add(p)
   rows.append((0,0));continue
  fs=oddfactors(p+1)
  for q in fs:
   if q not in V or fs.count(q)>1:r=0
   else:
    r=next((r for r in sorted(yes) if r!=p and (r+1)%q==0),None)
    if r is None:continue
    Y.add(r)
   primes.add(q);rows.append((q,r));break
  else:raise ValueError(p)
 certparts.append(f'\nprivate def {label} : Cut where\n  present := '+pp(sorted(Y))+'\n  absent := '+pp(sorted(B))+'\n  keep := '+pp(sorted(V))+'\n  witnesses := '+pp(rows)+f'\n\nset_option maxRecDepth 15000 in\nset_option maxHeartbeats 2500000 in\nprivate theorem {label}Ok : certified {label} = true := by decide +kernel\n')
 def mem(L):
  if not L:return '(by intro q h; exact (List.not_mem_nil h).elim)'
  if len(L)==1:return f'(by intro q h; simp only [{label}, List.mem_cons, List.not_mem_nil, or_false] at h; subst q; assumption)'
  return f'(by intro q h; simp only [{label}, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with '+' | '.join('rfl' for _ in L)+' <;> assumption)'
 numeric.append((label,len(V),hi))
 return pad+f'exact reject {label} {label}Ok '+mem(Y)+' '+mem(B)+'\n'
code='  by_cases h277 : 277 ∈ P\n  · exact Or.inl (unput 277 h277)\n  right\n'
for x in [541,577]:
 code+=f'  have h{x} : {x} ∈ P := by\n    by_contra absent{x}\n'+step(core.copy(),{277,x},'ban277and'+str(x),'    ')
chg('witnessPrimes',sorted(primes))
a=out.index('  rcases hq with',out.index('private theorem witnessPrime'));b=out.index('\n',a)
out=out[:a]+'  rcases hq with '+' | '.join('rfl' for _ in primes)+' <;> norm_num'+out[b:]
out+=''.join(certparts)+'\nend OMA.Surviving139\n'
a=old.index('open OMA.PrimeSupport139\n'); b=old.index('theorem OMA.solution :',a)
out+=old[a:b].replace('OMA.PrimeSupport139','OMA.Surviving139')
out+='''theorem OMA.case139_supplier_split (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (hn5 : 5 ∣ n) (he4 : 4 ∣ n.factorization 17) (hn139 : 139 ∣ n)
    (ha : 20 ≤ padicValNat 2 n)
    (five : ∀ p ∈ ({31,61,67,127,271} : Finset ℕ), p ∣ n) :
    277 ∣ n ∨ (541 ∣ n ∧ 577 ∣ n) := by
'''
out+=old[old.index('  obtain ⟨d17, simples⟩ :=',b):old.index('  have f31 :',b)]
for x in [31,61,67,127,271]:
 out+=f'  have h{x} := put {x} (by decide) (five {x} (by decide)) (by decide) (by decide)\n'
out+='''  have unput (q : ℕ) (h : q ∈ P) : q ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1)
'''+code+'  exact ⟨unput 541 h541, unput 577 h577⟩\n'
(s/'SupplierSplit.lean').write_text(out)
for label,l,r in numeric:print(label,l,float(r))
print('universe size',len(U),'smooth values',len(vals),'max ceiling',float(max(r for _,_,r in numeric)))
