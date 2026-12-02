"""Check the G29 incidence graph and independence number from exact coordinates."""
from ast import literal_eval
from fractions import Fraction
from functools import cache
from itertools import combinations
from pathlib import Path
import hashlib, json, re
from math import isqrt

proof = (Path(__file__).resolve().parents[3] / "oma/proofs" /
         "Erdos1070.erdos_1070.variants.matolcsi_ruzsa_varga_zsamboki_graphs.lean")
raw = proof.read_bytes()
assert hashlib.sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest() == "6c189b0fff2ef37af726b54cf41dafc6b0b16f57"
source = raw.decode()
coords = literal_eval(re.search(r"def vertices : Fin 29 → Coordinates := !(\[.*?\])\ndef edges",source,re.S)[1])
listed = {tuple(e) for e in literal_eval(re.search(r"def edges : List .*? := (\[.*?\])\n",source)[1])}
scale = int(re.search(r"def scaleFactor : ℤ := (\d+)",source)[1])

def scalar(a, level):
    return (scalar(a,level-1),scalar(0,level-1)) if level else a

radicands = (3,scalar(11,1),scalar(5,2),(((830,0),(0,158)),((0,0),(0,0))))
boxes = []

def add(a,b):
    return a+b if isinstance(a,int) else (add(a[0],b[0]),add(a[1],b[1]))

def neg(a):
    return -a if isinstance(a,int) else (neg(a[0]),neg(a[1]))

def mul(a,b,level):
    if not level:
        return a*b
    u,v=a
    w,z=b
    product=lambda x,y:mul(x,y,level-1)
    return (add(product(u,w),product(radicands[level-1],product(v,z))),
            add(product(u,z),product(v,w)))

def bounds(a,level):
    if not level:
        return a,a
    lo,hi=bounds(a[0],level-1)
    tails=[u*v for u in boxes[level-1] for v in bounds(a[1],level-1)]
    return lo+min(tails),hi+max(tails)

precision=10**20
for level,radicand in enumerate(radicands):
    lower,upper=bounds(radicand,level)
    lo=Fraction(isqrt(int(lower*precision**2)),precision)
    hi=Fraction(isqrt(int(upper*precision**2))+1,precision)
    assert 0<lo and lo**2 <= lower <= upper <= hi**2
    boxes.append((lo,hi))

adj=[0]*len(coords)
edges=set()
for i,j in combinations(range(len(coords)),2):
    dx,dy=(add(x,neg(y)) for x,y in zip(coords[i],coords[j]))
    squared=add(mul(dx,dx,4),mul(dy,dy,4))
    lower,upper=bounds(squared,4)
    assert lower>0
    if squared==scalar(scale**2,4):
        adj[i]|=1<<j
        adj[j]|=1<<i
        edges.add((i,j))
    else:
        assert not lower<=scale**2<=upper, (i,j)
assert edges==listed

@cache
def max_independent(mask):
    if not mask:
        return ()
    bit=mask & -mask
    i=bit.bit_length()-1
    return max(max_independent(mask^bit),
               (i,)+max_independent((mask^bit)&~adj[i]),key=len)

witness=max_independent((1<<len(coords))-1)
assert all((i,j) not in edges for i,j in combinations(witness,2))
color_classes = [[2,3,4,6,9,12,15,16,19,23,25], [0,1,7,10,14,18,21,26],
                 [5,8,11,13,17,20,22,24,27,28]]
triangle = [5,7,15]
assert sorted(v for cls in color_classes for v in cls)==list(range(29))
assert all(pair not in edges for cls in color_classes for pair in combinations(cls,2))
assert all(pair in edges for pair in combinations(triangle,2))
if __name__=="__main__":
    print(json.dumps(dict(vertices=len(coords),edges=len(edges),independence_number=len(witness),
                          independence_ratio=str(Fraction(len(witness),len(coords))),
                          independent_vertices=witness, proper_three_coloring=color_classes, triangle=triangle),indent=2))
