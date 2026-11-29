# Independent check of each progression in an s938 log: (1) every member is powerful, by trial division to 10^6.2
# and a square test of the cofactor; (2) no powerful number lies strictly between consecutive members, by testing
# for every squarefree b <= X^(1/3) whether some a^2 b^3 falls in the open gap.
import sys
from math import isqrt
X=int(float(sys.argv[2]))
B=round(X**(1/3))+2
while B**3>X: B-=1
ps=[p for p in range(2,1600000) if all(p%q for q in range(2,isqrt(p)+1))] if False else None
# simple sieve
N=1600000; s=bytearray([1])*N; s[0]=s[1]=0
for i in range(2,isqrt(N)+1):
    if s[i]: s[i*i::i]=bytearray(len(range(i*i,N,i)))
ps=[i for i in range(N) if s[i]]
def powerful(m):
    for p in ps:
        if p*p*p>m: break
        if m%p==0:
            m//=p
            if m%p: return False
            while m%p==0: m//=p
    return m==1 or isqrt(m)**2==m
sf=bytearray([1])*(B+1)
for p in range(2,isqrt(B)+1):
    for j in range(p*p,B+1,p*p): sf[j]=0
def none_between(lo,hi):  # no powerful v with lo < v < hi
    for b in range(1,B+1):
        if not sf[b]: continue
        b3=b**3
        if b3>=hi: break
        a=isqrt(lo//b3)+1   # smallest a with a^2 b3 > lo (a^2 b3 >= (floor(lo/b3)+1)... check)
        while a*a*b3<=lo: a+=1
        if a*a*b3<hi: return False
    return True
ok=bad=0
for line in open(sys.argv[1]):
    if not line.startswith('AP'): continue
    n1,n2,n3=map(int,line.split()[1:4])
    good = n2-n1==n3-n2 and all(powerful(v) for v in (n1,n2,n3)) and none_between(n1,n2) and none_between(n2,n3)
    if good: ok+=1
    else: bad+=1; print("FAIL",line.strip())
print("checked",ok,"failed",bad)
