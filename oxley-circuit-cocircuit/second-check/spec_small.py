# brute-force circuit-cocircuit intersection sizes for a self-dual code (circuits = cocircuits = minimal codewords)
import sys, numpy as np
sys.path.insert(0,'.')
from mine import load, allwords, minimal
n,rows=load(sys.argv[1]); W=[int(x) for x in allwords(rows) if x]
M=[c for c in W if minimal(c,rows,n)]
A=np.array(M,dtype=np.uint64); sizes=set()
tbl=np.array([bin(i).count('1') for i in range(256)],dtype=np.uint8)
for c in M:
    x=A&np.uint64(c); s=np.zeros(len(A),dtype=np.uint8)
    for sh in range(0,64,8): s+=tbl[(x>>np.uint64(sh))&np.uint64(255)]
    sizes|=set(np.unique(s).tolist())
print(sys.argv[1].split('/')[-1], "minimal codewords", len(M), "max wt", max(bin(c).count('1') for c in M), "intersection sizes", sorted(sizes))
