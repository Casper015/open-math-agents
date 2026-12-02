"""Verify the actual finite tables embedded in the cloud sources using exact integers."""
import ast,re,hashlib,json
from math import prod,isqrt
from fractions import Fraction as F
from pathlib import Path
s=Path(__file__).resolve().parent
def primal(p):return p>1 and all(p%j for j in range(2,isqrt(p)+1))
def numberlist(src,key):
 m=re.search(r'private def '+key+r' : List ℕ :=\s*(\[[^\]]*\])',src,re.S)
 return ast.literal_eval(m[1])
def check(file,N):
 src=(s/file).read_text()
 U=numberlist(src,'universe139');V=numberlist(src,'smoothValues');fac=numberlist(src,'properFactors')
 if N==200000:M=numberlist(src,'multipliers')
 else:M=sum((numberlist(src,'bases'+str(i)) for i in range(len(re.findall(r'private def bases\d+ : List',src)))),[])
 assert all(primal(q) for q in M+U)
 Vset=set(V)
 assert len(V)==len(Vset) and 1 in Vset
 for q in M:
  assert all(j*q in Vset for j in V if j*q<N+1)
 assert len(V)==len(fac) and all(v<=2 or v-1 in U or 1<d<v-1 and (v-1)%d==0 for v,d in zip(V,fac))
 req={3,5,7} if N==200000 else {3,5,7,31,277,487}
 assert set(U)-req<=set(M)
 WP=set(numberlist(src,'witnessPrimes'));assert all(primal(q) for q in WP)
 bounds=[]
 seed=(1+F(1,2**20))*(1+F(1,17**4))
 for name,A,B,C,W in re.findall(r'private def (\w+) : Cut where\s*present := (\[[^\]]*\])\s*absent := (\[[^\]]*\])\s*keep := (\[[^\]]*\])\s*witnesses := (\[[^\]]*\])',src,re.S):
  A,B,C,W=map(ast.literal_eval,(A,B,C,W))
  assert len(W)==len(U) and len(set(C))==len(C)
  for p,(q,r) in zip(U,W):
   assert p in C or p in B or (q in WP and q not in (2,17) and (p+1)%q==0 and (q<p and q not in C or (p+1)%(q*q)==0 or r in A and r!=p and (r+1)%q==0)),(name,p,q,r)
  cap=seed*F(prod(p+1 for p in C),prod(C))*F(N+1,N-1)**len(C)*F(N+1,N-3)**5*F(17**5,17**5-5)
  assert cap<2;bounds.append(cap)
 assert bounds
 assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',src)
 return dict(file=file,sha256=hashlib.sha256(src.encode()).hexdigest(),cutoff=N,baseSize=len(U),smoothValues=len(V),cuts=len(bounds),maxBoundApprox=float(max(bounds)))
def donors():
 P=(3,5,7,31,61,67,127,139,271)
 bare=F(prod(p+1 for p in P),prod(P))
 four=[277,487,541,577]
 over=bare*F(prod(p+1 for p in four),prod(four))
 assert bare*(1+F(1,17**4))*(1+F(1,2**28)) <2 and over>2
 assert sum(((p+1)&-(p+1)).bit_length()-1 for p in P)==27
 assert sum(((p+1)&-(p+1)).bit_length()-1 for p in [487,541,577])==5
 checks={}
 for q,bound in [(139,4447),(277,8863),(487,15583),(541,4327),(577,1153)]:
  hits=[p for p in range(q-1,bound,q) if primal(p)]
  for p in hits:
   assert (p==277 and q==139) or (p+1)%3==0 or (p+1)%5==0 or (p+1)%7==0 or (p+1)%13==0
  checks[q]=hits
 assert pow(2,72,577)==576 and pow(17,144,577)==576
 for b,q,order in [(2,577,144),(17,577,288)]:
  assert pow(b,order,q)==1 and all(pow(b,i,q)!=1 for i in range(1,order))
 assert pow(17,16,257)==256 and primal(257) and (257+1)%3==0
 return dict(nineProductApprox=float(bare),fourAddedProductApprox=float(over),candidateSuppliersBelowThreshold=checks)
report=dict(leanSources=[check('SupplierSplit.lean',200000),check('Supplier487.lean',15000000)],arithmetic=donors())
print(json.dumps(report,indent=2))
