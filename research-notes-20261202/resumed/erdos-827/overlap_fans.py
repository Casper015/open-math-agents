"""Produce the two rich-fan configurations in the R2 reduction, exactly over Q."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd,lcm
from collections import Counter
import json,random
from integer_fan import det,circle,radius

rng=random.Random(8237)

def projective(x,y):
    z=lcm(x.denominator,y.denominator)
    a,b=int(z*x),int(z*y);g=gcd(gcd(a,b),z)
    return a//g,b//g,z//g

def point_sum(u,v):
    return projective(F(u[0])+v[0],F(u[1])+v[1])

def center(t):
    w=F(rng.randint(-10000,10000),101)
    c=(1-w*w)/(1+w*w);s=2*w/(1+w*w)
    return c-t*s,s+t*c

def candidate(on):
    pts=[(0,0,1),(2,0,1),(0,2,1)]
    specs=((1 if on else 4,13),(2,9),(3,9))
    for t,n in specs:
        if t==1:
            centers=[(1,-1),(1,1),(-1,1)]+[center(t) for _ in range(n-3)]
        else:
            centers=[(1,-t),(1,t),center(t),center(t),(-t,1),(t,1)]
            centers.extend(center(t) for _ in range(n-len(centers)))
        for u,v in zip(centers,centers[1:]+centers[:1]):
            z=point_sum(u,v)
            if z not in pts:pts.append(z)
    while len(pts)<37:
        pts.append(projective(F(rng.randint(-10000,10000),101),F(rng.randint(-10000,10000),103)))
    return pts,specs

def audit(X,specs,on):
    circles=set(); radii={};fan={}
    for i,j,k in combinations(range(37),3):
        if not det(X[i],X[j],X[k]):return
        c=circle(X[i],X[j],X[k])
        if c in circles:return
        circles.add(c);r=radius(c);radii[(i,j,k)]=r
        if i==0:fan.setdefault(r,[]).append((j,k))
    groups=[]
    for t,minimum in specs:
        r=(1+t*t,1);edges=fan.get(r,[])
        if len(edges)<minimum or not {1,2}<=set(v for e in edges for v in e):return
        groups.append([r[0],len(edges)])
    if (radii[(0,1,2)][0] in [g[0] for g in groups])!=on:return
    y=next(a for a in combinations(range(37),5) if len({radii[b] for b in combinations(a,3)})==10)
    return {'base_in_rich_radii':on,'squared_radii_and_fan_sizes':groups,'rainbow_indices':y,'points':X}

result=[]
for on in (False,True):
    for _ in range(100):
        X,specs=candidate(on)
        r=audit(X,specs,on)
        if r:result.append(r);break
    else:raise AssertionError(on)
print(json.dumps(result))
