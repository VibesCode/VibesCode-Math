import math, sys
from sympy import divisors, isprime
# (A) rows of four, squares: s^2(V^2-1)=U^2-1, V=n^2+5n+5, U=m^2+5m+5; (sV-U)(sV+U)=s^2-1 with 0<sV-U.
def tri(V):  # V = t^2+5t+5, t>=0 ?  disc 25-4(5-V)=4V+5
    D=4*V+5; r=math.isqrt(D)
    if r*r!=D or (r-5)%2 or r<5: return None
    return (r-5)//2
sols=[]
for s in range(2,2379):
    N=s*s-1
    for d in divisors(N):
        e=N//d
        if d>=e or (d+e)%2: continue
        sV=(d+e)//2; U=(e-d)//2
        if sV%s: continue
        V=sV//s; n=tri(V); m=tri(U)
        if n is None or m is None: continue
        if m>=n+4: sols.append((s,n,m))
print("A sols", sols)
# direct cross-check of the one solution
s,n,m=2378,32,1679
P=lambda t:(t+1)*(t+2)*(t+3)*(t+4)
print("A check", P(m)==s*s*P(n))
# (B) Erdos 1056: k intervals with product = 1 mod p <=> k+1 indices j_0<..<j_k < p with equal factorial residue j! mod p
def maxmult(p):
    f=1; cnt={1:1}
    for j in range(1,p):
        f=f*j%p; cnt[f]=cnt.get(f,0)+1
    return max(cnt.values())
p=2374649; assert isprime(p)
print("B p", p, "max multiplicity of j! mod p, 0<=j<p:", maxmult(p))
