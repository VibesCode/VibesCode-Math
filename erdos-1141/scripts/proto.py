import sys
from math import gcd, isqrt
X=int(sys.argv[1]); PB=int(sys.argv[2])
ps=[p for p in range(2,PB) if all(p%q for q in range(2,isqrt(p)+1))]
P=1
for p in ps: P*=p
def isprime(r): return r>1 and all(r%d for d in range(2,isqrt(r)+1))
mem=[]; hard=[]; maxk=0; tot=0
for n in range(X+1):
    found=False; k=1
    while k*k<n:
        tot+=1
        if gcd(n,k)==1:
            r=n-k*k; g=gcd(r,P)
            if r<2 or (1<g<r) or any(r%p==0 and p<r for p in ps): found=True; break
        k+=1
    if found: maxk=max(maxk,k); continue
    # verify truly member
    if all(gcd(n,k)!=1 or isprime(n-k*k) for k in range(0,isqrt(n)+2) if k*k<n): mem.append(n)
    else: hard.append(n)
print("members",mem); print("hard",hard[:20],len(hard)); print("maxk",maxk,"inner steps",tot)
