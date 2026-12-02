from math import isqrt

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def product(z,w,m):
    a,b=z;c,d=w
    return (a*c-2*b*d)%m,(a*d+b*c)%m

def fp(u,v,q,m):
    s=(1,0);r=(u%m,v%m)
    while q:
        if q&1:s=product(s,r,m)
        r=product(r,r,m);q//=2
    return sum(s)%m

def q2_possible(q):
    eps=pow(-2,(q-1)//2,q)
    return any(fp(2-eps*v,v,q,q*q)==2 for v in range(q))

for q in range(5,200):
    if prime(q):print(q,q2_possible(q))
