# Independent check (pure Python, no shared code with spec.c) of the certificate for "Oxley's conjecture fails at k":
#  (1) G generates a doubly-even self-dual binary code C of length n (rank n/2, rows orthogonal, row weights = 0 mod 4);
#  (2) minimum distance of C is >= 8 (full Gray-code enumeration);
#  (3) a witness codeword c of weight k exists and is minimal (no other nonzero codeword supported inside supp c):
#      dim{x in C : supp x in supp c} = rank(G) - rank(G restricted to the complement of supp c) = 1;
#  (4) k is the largest weight of a minimal codeword: every codeword of weight > n/2 is non-minimal is NOT needed;
#      instead we use the bound wt(minimal) <= n - dim + 1 = n/2 + 1, so with k = n/2 = 0 mod 4 no minimal weight exceeds k.
# Then M = M[G] is identically self-dual, circuits = cocircuits = supports of minimal codewords, c gives |c cap c| = k,
# and no circuit-cocircuit intersection has size k-2 (see RESULT.md, Lemma).
import sys, random
def rank(vs):
    b=[]
    for v in vs:
        for x in b: v=min(v,v^x)
        if v: b.append(v)
    return len(b)
f=open(sys.argv[1]).read().split(); n,kd=int(f[0]),int(f[1]); G=[int(x,16) for x in f[2:2+kd]]
pc=lambda x: bin(x).count('1')
assert rank(G)==n//2==kd, 'dimension'
assert all(pc(a&b)%2==0 for a in G for b in G) and all(pc(a)%4==0 for a in G), 'doubly-even self-dual'
c=0; d=n
for t in range(1,1<<kd):
    c^=G[(t&-t).bit_length()-1]; w=pc(c)
    if w<d: d=w
assert d>=8, 'distance'
k=n//2; assert k%4==0
full=(1<<n)-1; random.seed(7)
while True:
    x=0
    for g in G:
        if random.random()<0.5: x^=g
    if pc(x)==k and rank(G)-rank([g&(full&~x) for g in G])==1: break
print('n',n,'d',d,'witness circuit of size k =',k,':',sorted(i for i in range(n) if x>>i&1))
print('CERTIFIED: Oxley conjecture fails at k =',k)
