"""Independent exact verifier for the finite exponent certificate in sieve.json."""
import json
from math import isqrt, comb
from pathlib import Path

def eratosthenes(n):
    flags=bytearray([1])*(n+1);flags[:2]=b'\0\0'
    for i in range(2,isqrt(n)+1):
        if flags[i]:flags[i*i::i]=bytes((n-i*i)//i+1)
    return [i for i,ok in enumerate(flags) if ok]

d=json.loads(Path('sieve.json').read_text())
bound=d['limit']
prime_list=eratosthenes(max(bound,isqrt(max(row[1] for row in d['split']))))
expected={i for i in prime_list if 5<=i<=bound}
record={}

def take(q,kind):
    assert q in expected and q not in record
    record[q]=kind

for q,l,s,h in d['split']:
    take(q,'split')
    # Independent generator check: enumerate roots of unity by multiplying h.
    assert l>2 and (l-1)%q==0 and (s*s+2)%l==0
    for r in prime_list:
        if r*r>l: break
        assert l%r!=0
    t=(l-1)//q
    vals={0}; a=1
    for _ in range(t):
        assert a not in vals
        vals.add(a);a=a*h%l
    assert a==1
    # For each possible A solve for B uniquely. s=1 mod l would force l=3.
    inv=pow(s-1,-1,l)
    assert all(((4*s-(s+1)*a)*inv)%l not in vals for a in vals)

for q in d['frobenius']:
    take(q,'q^2')
    # Homogeneous binomial form, independently of repeated-squaring enumeration.
    coeff=[comb(q,j)*(-2)**(j//2) for j in range(q+1)]
    m=q*q
    for u in range(q):
        for v in range(q):
            assert sum(c*pow(u,q-j,m)*pow(v,j,m) for j,c in enumerate(coeff))%m!=2

assert sorted(d['remaining'])==[7,11,13]
for q in d['remaining']:
    take(q,'thue')
assert set(record)==expected
print(bound,len(expected),{kind:list(record.values()).count(kind) for kind in set(record.values())})
