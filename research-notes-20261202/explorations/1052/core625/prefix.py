"""Explore the abundance intervals for the 5^4 core and one specified exceptional prime."""
from fractions import Fraction as Q
from math import isqrt, prod
from collections import Counter

def factors(n):
    i=2
    out={}
    while i*i<=n:
        while n%i==0: n//=i;out[i]=out.get(i,0)+1
        i=3 if i==2 else i+2
    if n>1:out[n]=1
    return out

def closure(r):
    inc={3,79,157,313,r}; todo=list(inc); charges=Counter({313:1,5:1})
    while todo:
        p=todo.pop()
        for q,v in factors(p+1).items():
            if q==2: continue
            charges[q]+=v
            if q!=5 and q not in inc:
                inc.add(q);todo.append(q)
    return inc,charges

def search(T,r,amin,parents=None):
    sieve=bytearray([1])*(T+1)
    sieve[:2]=bytes(2)
    for q in range(2,isqrt(T)+1):
        if sieve[q]:sieve[q*q::q]=bytes(1+(T-q*q)//q)
    forced,initial=closure(r)
    opt=[];need={}
    possible={p for p in forced if initial[p]==0}
    for p in range(7,T+1,6):
        if not sieve[p] or p in forced:continue
        ds={q:v for q,v in factors(p+1).items() if q!=2}
        if any((q==5 and initial[q]+v>4) or (q!=5 and (q not in possible or v!=1)) for q,v in ds.items()):continue
        opt.append(p);need[p]=ds;possible.add(p)
    seen=0; survivors=[]
    def runs(i,S,charges,num,den):
        nonlocal seen
        if num>=2*den:return
        if i==len(opt):
            seen+=1
            heads=sum(not charges.get(p) for p in S)
            b=4-charges[5]
            large=(T+1)**(heads+b)*(T-1)
            denom=(T-1)**(heads+b)*(T-5)
            if num*large*((1<<amin)+1)>=2*den*denom*(1<<amin):
                survivors.append(tuple(sorted(S)))
            return
        p=opt[i]
        runs(i+1,S,charges,num,den)
        ds=need[p]
        if all(((v+charges.get(q,0)<=4) if q==5 else (q in S and v+charges.get(q,0)<=1)) for q,v in ds.items()):
            ch=charges.copy()
            for q,v in ds.items():ch[q]+=v
            runs(i+1,S|{p},ch,num*(p+1),den*p)
    if parents is None:
        runs(0,forced,initial,626*prod(p+1 for p in forced),625*prod(forced))
    else:
        last,prev=parents
        for tup in prev:
            S=set(tup); c=initial.copy()
            for p in S-forced:
                for q,v in need[p].items():c[q]+=v
            i=sum(p<=last for p in opt)
            runs(i,S,c,626*prod(p+1 for p in S),625*prod(S))
    return seen,survivors

if __name__=='__main__':
    import sys
    T=int(sys.argv[1]);amin=int(sys.argv[2])
    for r in (11,23,29,47,59):
        prev=None
        for m in (50,100,200,400,800,1600,3200,6400,12800):
            if m>T:break
            seen,sv=search(m,r,amin,prev)
            print(r,m,seen,len(sv),flush=True);prev=(m,sv)
            if not sv:break
