import math,json,itertools,sys
from pathlib import Path
from functools import lru_cache
mins=json.load(open('min-shapes.json'));E0=lambda d:mins[str(121//d)][0]
phi=lambda d:sum(math.gcd(i,d)==1 for i in range(1,d+1))
def read(d,b):return json.load(open(f'near-{121//d}-{b//phi(d)}.json'))
Amax=int(sys.argv[1]) if len(sys.argv)>1 else 350; cap=int(sys.argv[2]) if len(sys.argv)>2 else 170; A=read(2,Amax);side=32
def bit(x,y):return 1<<((x+10)*side+(y+10))
def bits(shape):return sum(bit(x,y) for x,y in shape)
def dims(s):return max(x for x,y in s)+1,max(y for x,y in s)+1
@lru_cache(100000)
def moment(z):
 k=z.bit_count();sx=sy=ss=0
 while z:
  m=z&-z;u,v=divmod(m.bit_length()-1,side);z-=m
  sx+=u;sy+=v;ss+=u*u+v*v
 return k*ss-sx*sx-sy*sy
@lru_cache(None)
def other(d,w,h):
 out={}
 for e,s in read(d,cap):
  for a,b,sw in itertools.product((-1,1),(-1,1),(0,1)):
   t=[(a*y,b*x) if sw else (a*x,b*y) for x,y in s];i=min(x for x,y in t);j=min(y for x,y in t)
   t=[(x-i,y-j) for x,y in t];u,v=dims(t)
   for x in range(w-11,12-u):
    for y in range(h-11,12-v):
     m=bits([(r+x,c+y) for r,c in t]);out[m]=phi(d)*(e-E0(d))
 return sorted((v,m) for m,v in out.items())
def need(d,z,w,h):
 f=2*d;cnt=121//f;best=cap+1
 for v,m in other(d,w,h):
  if v>=best:break
  u=z&m
  if u.bit_count()==cnt:best=min(best,v+phi(f)*(moment(u)-E0(f)))
 return best
low=Amax+1
for e,s in A:
 v=e-E0(2)
 if v>=low:continue
 m=bits(s);w,h=dims(s)
 for d in (3,5,13):
  v+=need(d,m,w,h)
  if v>=low:break
 low=min(low,v)
print('common S2, classes 2,3,5,6,10,13,26: excess at least',low,'plus separate (4,7,28) gives',387700+low+14)
