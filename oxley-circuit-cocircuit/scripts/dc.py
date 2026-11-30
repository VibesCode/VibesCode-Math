# random search for a doubly-even self-dual double circulant code [2m, m, >=8]: G = [I | A], A circulant, A A^T = I, wt(row) = 3 mod 4
import sys, random, itertools
m=int(sys.argv[1]); seed=int(sys.argv[2]); random.seed(seed)
def rows_of(a):
    return [sum(((a>>((j-s)%m))&1)<<j for j in range(m)) for s in range(m)]
def pc(x): return bin(x).count('1')
for trial in range(200000):
    w=random.choice([w for w in range(3,m,4)])
    a=sum(1<<i for i in random.sample(range(m),w))
    R=rows_of(a)
    if not all(pc(R[i]&R[j])%2==(1 if i==j else 0) for i in range(m) for j in range(i,m)): continue
    G=[(1<<i)|(R[i]<<m) for i in range(m)]
    # min distance check: enumerate codewords of the m-dim code by Gray code
    c=0; d=10**9; ok=True
    for t in range(1,1<<m):
        c^=G[(t&-t).bit_length()-1]; wt=pc(c)
        if wt<8: ok=False; break
    if ok:
        print(2*m,m); [print('%x'%g) for g in G]; print(0); sys.exit(0)
print('none',file=sys.stderr); sys.exit(1)
