"""Exact extension envelopes for compatible sets of simple odd primes in the 625,59 branch."""
from prefix import Q,closure,factors,prod,isqrt

def extensions(T,U,S,r=59,amin=30):
    fixed,charges=closure(r)
    for p in S-fixed:
        for q,v in factors(p+1).items():
            if q!=2: charges[q]+=v
    B=4-charges[5]; assert B>=0
    heads={p for p in S if charges[p]==0}
    possible=set(heads); arcs={}
    for p,ds in rows:
        if p<=T:continue
        if p>U:break
        if ds.get(5,0)>B or any(q!=5 and (v>1 or q not in possible) for q,v in ds.items()):continue
        possible.add(p);arcs[p]=ds
    g=Q(U+1,U-1)
    gain={p:g for p in possible}; terminals=Q(1); kn=[Q(1)]*(B+1)
    for p,ds in reversed(list(arcs.items())):
        w=gain[p]*Q(p+1,p)
        small=[q for q in ds if q!=5]
        if small:
            q=min(small);gain[q]=max(gain[q],w)
        elif 5 in ds:
            t=ds[5]
            for b in reversed(range(t,B+1)):kn[b]=max(kn[b],kn[b-t]*w)
        else:terminals*=w
    base=Q(626,625)*prod(Q(p+1,p) for p in S)
    # All large Mersenne terminal tails, with p+1 doubling over all exponents.
    cap=base*Q(2**amin+1,2**amin)*prod(gain[h] for h in heads)*kn[B]*g**B*terminals*Q(U-1,U-5)
    return cap

def make_rows(U):
    spf=list(range(U+2))
    for p in range(2,isqrt(U+1)+1):
        if spf[p]!=p:continue
        for m in range(p*p,U+2,p):
            if spf[m]==m:spf[m]=p
    output=[]
    for p in range(7,U+1,6):
        if spf[p]!=p:continue
        t=p+1;ds={}
        while t%2==0:t//=2
        while t>1:
            i=spf[t];ds[i]=ds.get(i,0)+1;t//=i
        output.append((p,ds))
    return output

if __name__=='__main__':
    import sys
    from prefix import search
    U=int(sys.argv[1]);rows=make_rows(U)
    prev=None
    for T in (50,100,200,400,800,1600,3200,6400,12800,25600,51200,102400,204800,409600,819200):
        seen,sv=search(T,59,30,prev)
        caps=[extensions(T,U,set(s)) for s in sv]
        sv=[s for s,c in zip(sv,caps) if c>=2]; prev=T,sv
        print(T,seen,len(caps),len(sv),float(max(caps,default=0)),flush=True)
        if not sv or T*2>=U:break
