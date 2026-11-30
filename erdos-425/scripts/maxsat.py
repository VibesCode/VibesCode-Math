# Second program for A400464: MaxSAT (RC2). Hard clauses: for any two different pairs {a,b},{c,d} (a<b, c<d)
# with ab = cd, not all of a,b,c,d chosen. Soft: choose each i. Optimum = n - cost.
import sys, time
from collections import defaultdict
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2
def solve(n):
    P=defaultdict(list)
    for a in range(1,n+1):
        for b in range(a+1,n+1): P[a*b].append((a,b))
    w=WCNF()
    for L in P.values():
        for i in range(len(L)):
            for j in range(i+1,len(L)):
                w.append([-v for v in sorted(set(L[i]+L[j]))])
    for i in range(1,n+1): w.append([i],weight=1)
    with RC2(w) as r:
        m=r.compute(); return n-r.cost, [v for v in m if 0<v<=n]
for n in range(int(sys.argv[1]),int(sys.argv[2])+1):
    t=time.time(); v,A=solve(n); print(n,v,round(time.time()-t,1),A,flush=True)
