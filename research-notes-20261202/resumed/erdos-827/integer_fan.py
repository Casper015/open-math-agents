from itertools import combinations
from math import gcd,prod
import json
from pathlib import Path

def points(values):
    directions=[(10000-t*t,200*t,10000+t*t) for t in values]
    out=[(0,0,1)]
    for (x,y,w),(u,v,t) in zip(directions,directions[1:]+directions[:1]):
        X=x*t+u*w; Y=y*t+v*w; Z=2*w*t; g=gcd(gcd(X,Y),Z)
        out.append((X//g,Y//g,Z//g))
    return out

def det(a,b,c):
    x,y,z=a;u,v,w=b;r,s,t=c
    return x*(v*t-s*w)-y*(u*t-r*w)+z*(u*s-v*r)

def circle(a,b,c):
    raw=[(x*x+y*y,x*z,y*z,z*z) for x,y,z in (a,b,c)]
    coeff=[(-1)**i*det(*(r[:i]+r[i+1:] for r in raw)) for i in range(4)]
    g=gcd(*coeff)*(1 if coeff[0]>0 else -1)
    return tuple(x//g for x in coeff)

def radius(c):
    a,b,d,e=c;u=b*b+d*d-4*a*e;v=4*a*a;g=gcd(u,v)
    return (u//g,v//g)

def verify(ts):
    X=points(ts); origin=0;R={}; color={}; pair={}
    for i,j,k in combinations(range(len(X)),3):
        if not det(X[i],X[j],X[k]):return None
        c=circle(X[i],X[j],X[k])
        if c in color:return None
        color[c]=1
        v=radius(c);R[(i,j,k)]=v
        if i==0 and v==(1,4):pair[(j,k)]=1
    if set(pair)!={(i,i+1) for i in range(1,36)}|{(1,36)}:return None
    c=next(c for c in combinations(range(37),5) if len({R[t] for t in combinations(c,3)})==10)
    return c

if __name__=='__main__':
    import random
    rng=random.Random(827)
    for trial in range(10):
        params=rng.sample(range(1,10000),36);sol=verify(params)
        if sol:
            print(json.dumps({'t_numerators':params,'denominator':100,'fan_radius':'1/2','fan_edges':36,'rainbow_five':sol}));break
