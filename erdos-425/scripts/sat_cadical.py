# Third program for A400464: a(n) = max |S|, S in {1..n}, products of two distinct elements all distinct.
# CNF: for each product value, every two distinct pairs {a,b},{c,d} (a<b, c<d, ab=cd; then a,b,c,d are distinct)
# give clause (-a -b -c -d). Primes p > n/2 occur in no collision, so they are forced in (sound: they can be added
# to any valid set). Cardinality >= k via pysat totalizer (CardEnc). Solved with CaDiCaL 1.9.5 (pysat).
import sys, time
from itertools import combinations
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
from sympy import isprime
def clauses(n):
    by={}
    for a,b in combinations(range(1,n+1),2): by.setdefault(a*b,[]).append((a,b))
    cl=[]
    for P,ps in by.items():
        for (a,b),(c,d) in combinations(ps,2): cl.append([-a,-b,-c,-d])
    return cl
def free_primes(n): return [p for p in range(2,n+1) if isprime(p) and 2*p>n]
def sat_ge(n,k,cl):
    enc=CardEnc.atleast(lits=list(range(1,n+1)),bound=k,top_id=n,encoding=EncType.totalizer)
    with Solver(name='cadical195',bootstrap_with=cl+enc.clauses+[[p] for p in free_primes(n)]) as s:
        r=s.solve(); m=s.get_model() if r else None
    return r,(sorted(v for v in m if 0<v<=n) if m else None)
def ok(S):
    seen=set()
    for a,b in combinations(S,2):
        if a*b in seen: return False
        seen.add(a*b)
    return True
for n in range(int(sys.argv[1]),int(sys.argv[2])+1):
    k=int(sys.argv[3+n-int(sys.argv[1])]); cl=clauses(n); t=time.time()
    r1,S=sat_ge(n,k,cl); r2,_=sat_ge(n,k+1,cl)
    print(n,"claimed",k,"SAT>=k",r1,"valid",ok(S) if S else None,"|S|",len(S) if S else None,"SAT>=k+1",r2,"%.0fs"%(time.time()-t),flush=True)
