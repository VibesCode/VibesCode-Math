# Erdos 931, a third check: windows of k consecutive integers with equal prime-factor sets.
# Brute: hash rad(window) for k=3..K, n<=N; report all (k1,n1,k2,n2) with k1>=k2>=3, n2>=n1+k1, same prime set.
# Idea: every prime of window 2 must divide window 1, so window 2 is (n1+k1)-smooth.
import sys, math
from collections import defaultdict
N=int(sys.argv[1]); K=int(sys.argv[2])
M=N+K+2
spf=list(range(M+1))
for i in range(2,int(M**0.5)+1):
    if spf[i]==i:
        for j in range(i*i,M+1,i):
            if spf[j]==j: spf[j]=i
def primeset(m):
    s=set()
    while m>1:
        p=spf[m]; s.add(p)
        while m%p==0: m//=p
    return s
gpf=[0]*(M+1)
ps=[None]*(M+1)
for m in range(2,M+1):
    s=primeset(m); ps[m]=s; gpf[m]=max(s)
H=defaultdict(list)
for k in range(3,K+1):
    for n in range(0,N+1):
        s=set()
        for i in range(1,k+1):
            if n+i>1: s|=ps[n+i]
        H[frozenset(s)].append((k,n))
sols=[]
for key,lst in H.items():
    if len(lst)<2: continue
    for (k1,n1) in lst:
        for (k2,n2) in lst:
            if k1>=k2>=3 and n2>=n1+k1: sols.append((k1,n1,k2,n2))
sols.sort()
for s in sols: print("SOL k1=%d n1=%d k2=%d n2=%d"%s)
print("total",len(sols))
# measurement: fraction of windows (k=3) whose max gpf <= y, for y=n1+k1 with n1+k1<=Y
for Y in (20,50,100,1000):
    c=sum(1 for n in range(N+1) if max(gpf[n+1],gpf[n+2],gpf[n+3])<=Y)
    print("k2=3 windows up to N that are %d-smooth: %d of %d"%(Y,c,N+1))
