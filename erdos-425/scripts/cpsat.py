# A400464 (Erdos 425): max |A|, A in {1..n}, all products ab (a<b in A) distinct. CP-SAT exact optimum.
import sys, time
from collections import defaultdict
from ortools.sat.python import cp_model
def solve(n, hint=None, tl=7200):
    m=cp_model.CpModel(); x=[None]+[m.NewBoolVar(f"x{i}") for i in range(1,n+1)]
    P=defaultdict(list)
    for a in range(1,n+1):
        for b in range(a+1,n+1): P[a*b].append((a,b))
    for v,L in P.items():
        if len(L)<2: continue
        ys=[]
        for a,b in L:
            y=m.NewBoolVar(""); m.AddBoolOr([x[a].Not(),x[b].Not(),y]); ys.append(y)
        m.Add(sum(ys)<=1)
    m.Maximize(sum(x[1:]))
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=4
    t=time.time(); st=s.Solve(m)
    A=[i for i in range(1,n+1) if s.Value(x[i])]
    return s.StatusName(st), int(s.ObjectiveValue()), int(s.BestObjectiveBound()), A, time.time()-t
for n in range(int(sys.argv[1]), int(sys.argv[2])+1):
    st,v,bd,A,t=solve(n)
    print(n, st, v, bd, round(t,1), A, flush=True)
