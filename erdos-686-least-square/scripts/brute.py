# Third, direct check: for n <= 2000 and every m, test s^2 * P4(n) = P4(m) with s a square root, s < 5000.
from math import isqrt
P=lambda t:(t+1)*(t+2)*(t+3)*(t+4)
hits=[]
for n in range(0,2001):
    pn=P(n); m=n+4
    smax=5000
    while P(m) <= smax*smax*pn:
        q,r=divmod(P(m),pn)
        if r==0:
            s=isqrt(q)
            if s*s==q and s>=2: hits.append((s,n,m))
        m+=1
print("direct n<=2000, s<5000:",hits)
