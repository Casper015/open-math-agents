"""Generate the second exact-arithmetic certificate, with at most 17 terminal cuts."""
from pathlib import Path
import sys,re,textwrap,ast
from fractions import Fraction as F
from math import log1p,log
sys.dont_write_bytecode=True
s=Path(__file__).resolve().parent
sys.argv=['replay','15000000'];exec((s/'replay487.py').read_text().split('record=[]')[0])
original=(s/'SupplierSplit.lean').read_text()
out='import SupplierSplit\n'+original[original.index('/-!'):original.index('private def ban277and541')]
out=out.replace('OMA.Surviving139','OMA.ThirdSupplier139')
a=out.index('/-!');b=out.index('-/',a)
out=out[:a]+'''/-! The remaining supplier alternative. Assume 277 and 487 are absent.
The only repeated odd base is 17, and 5, 61, 139 are fixed suppliers of
3, 31, and 5/7. These exclusions leave a sparse list of successors below
15000000. Disjoint-chain bounds account for unrestricted larger primes.
Every terminal cut has Euler-product upper bound strictly below 2. -/'''+out[b+2:]
def pp(a):return '\n    '.join(textwrap.wrap(str(a),width=110,break_long_words=False))
opts='set_option maxRecDepth 50000 in\nset_option maxHeartbeats 8000000 in\n'
broad={}
for p in range(3,N,2):
 if primal[p]!=p or p in (17,277,487):continue
 kids=children(p)
 if all(q in broad and owner.get(q,p)==p for q in kids):broad[p]=kids
U=sorted(set(broad)|blocked)
M=sorted(({2,17}|set(broad))-set(owner))
V=[1]
for q in M:
 part=V[:]
 while part:
  part=[v*q for v in part if v*q<=N];V.extend(part)
V.sort();fac=[0 if v<=2 or v-1 in U else primal[v-1] for v in V]
assert all(v<=2 or v-1 in U or 1<r<v-1 and (v-1)%r==0 for v,r in zip(V,fac))
def chg(name,L):
 global out
 out=re.sub(r'(private def '+name+r' : List ℕ :=\s*)\[[^\]]*\]',lambda m:m[1]+pp(L),out,count=1,flags=re.S)
for name,L in [('universe139',U),('smoothValues',V),('properFactors',fac)]:chg(name,L)
# Divide the smooth closure test into small closed propositions.
chunks=[M[i:i+6] for i in range(0,len(M),6)]
chunksrc='\n'.join(f'private def bases{i} : List ℕ := {cs}\n' for i,cs in enumerate(chunks))
chg('multipliers',[])
out=out.replace('private def multipliers : List ℕ :=\n  []',chunksrc+'\nprivate def multipliers : List ℕ :=\n  '+' ++ '.join(f'bases{i}' for i in range(len(chunks))))
insertPos=out.index('set_option maxRecDepth',out.index('private def properFactors'))
g='private def closeAt (p : ℕ) : Bool := smoothValues.all fun j => decide (15000001 ≤ j*p) || smoothValues.contains (j*p)\n\n'
for i,cs in enumerate(chunks):
 g+=opts+f'private theorem close{i} : bases{i}.all closeAt = true := by decide +kernel\n\n'
g+='private theorem allClosed : multipliers.all closeAt = true := by\n  simp only [multipliers, List.all_append, '+', '.join(f'close{i}' for i in range(len(chunks)))+', Bool.and_self]\n\n'
out=out[:insertPos]+g+out[insertPos:]
out=out.replace(' (by decide) (by decide +kernel) k hk hl h',' (by decide) allClosed k hk hl h',1)
out=out.replace('private theorem baseList {P : Finset ℕ} (R : Rules P) (h5 : 5 ∈ P) (h139 : 139 ∈ P) :','private theorem baseList {P : Finset ℕ} (R : Rules P) (h5 : 5 ∈ P) (h139 : 139 ∈ P)\n    (h61 : 61 ∈ P) (n277 : 277 ∉ P) (n487 : 487 ∉ P) :')
out=out.replace('    have allowed :','    by_cases mid : p = 61\n    · subst p; decide\n    have allowed :',1)
out=out.replace('q ≠ 7 → q ∈ multipliers','q ≠ 7 → q ≠ 31 → q ≠ 277 → q ≠ 487 → q ∈ multipliers')
k='      · rintro rfl; exact big (R.unique 7 hq two sev p hp 139 h139 hd (by decide))'
out=out.replace(k,k+'\n      · rintro rfl; exact mid (R.unique 31 hq two sev p hp 61 h61 hd (by decide))\n      · rintro rfl; exact n277 qP\n      · rintro rfl; exact n487 qP')
def coef(n):return (1+F(1,2**20))*(1+F(1,17**4))*F(n+1,n-3)**5*F(17**5,17**5-5)
oldc,newc=coef(200000),coef(N); trans={200000:N,200001:N+1,199999:N-1,oldc.numerator:newc.numerator,oldc.denominator:newc.denominator}
# Replace literals only in declarations that predated this larger universe, not in generated list entries.
parts=out.split('private def universe139',1);data,body=parts[1].split('private theorem smoothCover',1)
body=re.sub(r'(?<![0-9])(?:'+'|'.join(str(x) for x in trans)+r')(?![0-9])',lambda m:str(trans[int(m[0])]),body)
out=parts[0]+'private def universe139'+data+'private theorem smoothCover'+body
out=out.replace('set_option maxRecDepth 15000 in','set_option maxRecDepth 50000 in').replace('set_option maxHeartbeats 2500000 in','set_option maxHeartbeats 8000000 in')
# Select yes/no branches with approximate scores; acceptance is exact for every cut.
def possibility(y,b):
 owners=owner.copy()
 for p in y:
  for q in child[p]:owners[q]=p
 vs=set()
 for p in ps:
  if p not in b and all(q in vs and owners.get(q,p)==p for q in child[p]):vs.add(p)
 return vs
weights={p:log1p(1/p)+log1p(2/(N-1)) for p in ps}
threshold=log(2)-log(float(tails[0]))
extras=[];primes=set();num=0
def leaf(y,b,vs):
 global num
 num+=1
 rows=[];included=set();omitted=set();b=b|blocked
 for p in U:
  if p in vs or p in b:
   if p in b:omitted.add(p)
   rows.append((0,0));continue
  kids=children(p)
  for q in kids:
   if q not in vs or kids.count(q)>1:r=0
   else:
    r=next((r for r in sorted(y) if r!=p and (r+1)%q==0),None)
    if r is None:continue
    included.add(r)
   primes.add(q);rows.append((q,r));break
  else:raise AssertionError(p)
 k='case'+str(num)
 extras.append(f'private def {k} : Cut where\n  present := '+pp(sorted(included))+'\n  absent := '+pp(sorted(omitted))+'\n  keep := '+pp(sorted(vs))+'\n  witnesses := '+pp(rows)+'\n\n'+opts+f'private theorem {k}Ok : certified {k} = true := by decide +kernel\n')
 def mem(facts):
  if not facts:return '(by intro q h; exact (List.not_mem_nil h).elim)'
  return f'(by intro q h; simp only [{k}, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with '+' | '.join('rfl' for _ in facts)+' <;> assumption)'
 return f'exact reject {k} {k}Ok '+mem(included)+' '+mem(omitted)
def branch(y,b,pad):
 vs=possibility(y,b);h=bound(vs)
 if h<2:return pad+leaf(y,b,vs)+'\n'
 assert vs-y and y<=vs
 def gain(p):
  a=sum(weights[t] for t in possibility(y|{p},b));c=sum(weights[t] for t in possibility(y,b|{p}))
  return (max(a-threshold,0)+max(c-threshold,0),max(a,c),p)
 p=min(vs-y,key=gain)
 return pad+f'by_cases opt{p} : {p} ∈ P\n'+branch(y|{p},b,pad+'  ').replace(pad+'  ',pad+'· ',1)+branch(y,b|{p},pad+'  ').replace(pad+'  ',pad+'· ',1)
branchproof=branch(set(S),set(),'  ')
chg('witnessPrimes',sorted(primes));a=out.index('  rcases hq with',out.index('private theorem witnessPrime'));b=out.index('\n',a);out=out[:a]+'  rcases hq with '+' | '.join('rfl' for _ in primes)+' <;> norm_num'+out[b:]
out+='\n'.join(extras)+'\nend OMA.ThirdSupplier139\n'
end=original[original.index('open OMA.Surviving139\n'):original.index('  by_cases h277 :')]
end=end.replace('OMA.Surviving139','OMA.ThirdSupplier139').replace('OMA.case139_supplier_split','OMA.case139_must_277_or_487').replace('277 ∣ n ∨ (541 ∣ n ∧ 577 ∣ n) := by','277 ∣ n ∨ 487 ∣ n := by')
a=end.index('  have base :=');b=end.index('  have h31 :=',a);base=end[a:b];end=end[:a]+end[b:];a=end.index('  have unput')
end=end[:a]+'''  by_contra! none
  obtain ⟨no277,no487⟩ := none
  have missing (p : ℕ) (bad : ¬ p ∣ n) : p ∉ P :=
    fun mem => bad (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp mem).1))
  have n277 := missing 277 no277
  have n487 := missing 487 no487
'''+base.replace('baseList R f5 f139','baseList R f5 f139 h61 n277 n487')
out+=end+branchproof
out+='''

theorem OMA.case139_triple_split (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (hn5 : 5 ∣ n) (he4 : 4 ∣ n.factorization 17) (hn139 : 139 ∣ n)
    (ha : 20 ≤ padicValNat 2 n)
    (five : ∀ p ∈ ({31,61,67,127,271} : Finset ℕ), p ∣ n) :
    277 ∣ n ∨ (487 ∣ n ∧ 541 ∣ n ∧ 577 ∣ n) := by
  rcases OMA.case139_must_277_or_487 n hn repeated hn5 he4 hn139 ha five with h | h
  · exact Or.inl h
  rcases OMA.case139_supplier_split n hn repeated hn5 he4 hn139 ha five with d | d
  · exact Or.inl d
  exact Or.inr ⟨h,d⟩
'''
out=out.replace('private theorem witnessPrime {q',opts+'private theorem witnessPrime {q')
out+=(s/'outcome.part').read_text()
(s/'Supplier487.lean').write_text(out)
print('positive universe',len(U),'smooth values',len(V),'distinct prime witnesses',len(primes),'exact terminal cuts',num)
