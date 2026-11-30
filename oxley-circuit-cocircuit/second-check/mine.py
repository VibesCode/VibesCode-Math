# Separately written check: doubly-even self-dual, d>=8 (full enumeration), witness minimal codeword of weight n/2.
import sys, numpy as np
def load(path):
    t=open(path).read().split(); n,m=int(t[0]),int(t[1]); rows=[int(x,16) for x in t[2:2+m]]; return n,rows
def rank(vecs):
    basis=[]  # standard xor basis
    for v in vecs:
        for b in basis: v=min(v,v^b)
        if v: basis.append(v)
    return len(basis)
pc=lambda v: bin(v).count('1')
def allwords(rows):
    a=np.zeros(1,dtype=np.uint64)
    for r in rows: a=np.concatenate([a,a^np.uint64(r)])
    return a
def popcnt(a):
    a=a.copy(); c=np.zeros(a.shape,dtype=np.uint64)
    for s in range(0,64,8): c+=np.array([bin(i).count('1') for i in range(256)],dtype=np.uint64)[(a>>np.uint64(s))&np.uint64(255)]
    return c
def minimal(c,rows,n):
    # c minimal iff codewords supported in supp(c) form a 1-dim space: rank of rows restricted to complement = m-1
    comp=((1<<n)-1)&~c
    return rank([r&comp for r in rows])==len(rows)-1
def check(n,rows,label):
    m=len(rows); assert all(r < (1<<n) for r in rows)
    rk=rank(rows); de=all(pc(r)%4==0 for r in rows)
    so=all(pc(a&b)%2==0 for a in rows for b in rows)   # self-orthogonal; with rank n/2 => self-dual
    W=allwords(rows); w=np.concatenate([popcnt(W[i:i+(1<<20)]).astype(np.uint8) for i in range(0,len(W),1<<20)]); wts=sorted(set(int(x) for x in w))
    d=min(x for x in wts if x>0); de_all=all(x%4==0 for x in wts)
    # witness: first codeword of weight n/2 that is minimal
    cand=W[w==n//2]; wit=None
    for c in cand[:5000]:
        if minimal(int(c),rows,n): wit=int(c); break
    ok = rk==m==n//2 and n%8==0 and de and de_all and so and d>=8 and wit is not None
    print(f"{label}: n={n} rank={rk} self-orth={so} doubly-even(gens)={de} all-weights%4==0={de_all} weights={wts} d={d} minimal witness wt {n//2}: {hex(wit) if wit else None} => k={n//2} {'OK' if ok else 'FAIL'}")
    return ok
if __name__=="__main__":
    for p in sys.argv[1:]:
        n,rows=load(p); check(n,rows,p.split('/')[-1])
