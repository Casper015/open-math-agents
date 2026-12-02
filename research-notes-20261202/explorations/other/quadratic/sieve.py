"""Unconditional split-prime and q^2 obstructions for the Thue forms."""
from math import isqrt
from itertools import count
from pathlib import Path
import json

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def factors(n):
    ans=[]
    for r in range(2,isqrt(n)+1):
        if n%r==0:
            ans.append(r)
            while n%r==0:n//=r
    if n>1:ans.append(n)
    return ans

def mul(z,w,m):
    a,b=z;c,d=w
    return ((a*c-2*b*d)%m,(a*d+b*c)%m)

def pair_power(u,v,q,m):
    r=(u%m,v%m);s=(1,0)
    while q:
        if q&1:s=mul(s,r,m)
        r=mul(r,r,m);q//=2
    return sum(s)%m

def frobenius_obstructs(q):
    eps=pow(-2,(q-1)//2,q)
    return not any(pair_power(2-eps*v,v,q,q*q)==2 for v in range(q))

def sqrt_mod(n,l):
    # Tonelli--Shanks, with the output checked before use.
    odd=l-1; e=0
    while odd%2==0:e+=1;odd//=2
    z=next(z for z in count(2) if pow(z,(l-1)//2,l)==l-1)
    c=pow(z,odd,l);x=pow(n,(odd+1)//2,l);t=pow(n,odd,l)
    while t!=1:
        b=t*t%l;i=1
        while b!=1:b=b*b%l;i+=1
        b=pow(c,1<<(e-i-1),l);x=x*b%l;c=b*b%l;t=t*c%l;e=i
    assert (x*x-n)%l==0
    return x

def auxiliary(q, stop=300):
    for t in range(2,stop+1,2):
        l=t*q+1
        if l%8 not in (1,3) or not prime(l):continue
        s=sqrt_mod(-2%l,l)
        divs=factors(t)
        for u in count(2):
            h=pow(u,q,l)
            if all(pow(h,t//d,l)!=1 for d in divs):break
        vals={0}; v=1
        for _ in range(t):
            vals.add(v);v=v*h%l
        assert (v,len(vals))==(1,t+1)
        left={(s+1)*a%l for a in vals}
        if all((4*s-(s-1)*b)%l not in left for b in vals):return [q,l,s,h]

if __name__=='__main__':
    import sys
    limit=int(sys.argv[1])
    rows=[];frob=[];remain=[]
    for q in range(5,limit+1):
        if not prime(q):continue
        cert=auxiliary(q, 2000 if q>100 else 300)
        if cert:rows.append(cert)
        elif frobenius_obstructs(q):frob.append(q)
        else:remain.append(q)
    ans=dict(limit=limit,split=rows,frobenius=frob,remaining=remain)
    Path('sieve.json').write_text(json.dumps(ans)+'\n')
    print('counts',len(rows),len(frob),len(remain),'first remaining',remain[:70])
