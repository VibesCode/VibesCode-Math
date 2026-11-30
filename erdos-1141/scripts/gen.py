import sys
from math import gcd, isqrt
X=int(sys.argv[1]); out=sys.argv[2]; C=int(sys.argv[3])
NCH=-(-X//(6*C)); XC=6*C*NCH
ps=[p for p in range(2,50) if all(p%q for q in range(2,isqrt(p)+1))]
P=1
for p in ps: P*=p
FUEL=400
def comp(r): return r<2 or (1<gcd(r,P) and (gcd(r,P)<r or any(r%p==0 and p<r for p in ps)))
def wit(n): return any(k*k<n and gcd(n,k)==1 and comp(n-k*k) for k in range(FUEL))
def isprime(r): return r>1 and all(r%d for d in range(2,isqrt(r)+1))
M=[];H=[]
for n in range(XC):
    if n>=12 and n%6 not in (0,2): continue
    if wit(n): continue
    if all(gcd(n,k)!=1 or isprime(n-k*k) for k in range(isqrt(n)+2) if k*k<n): M.append(n); continue
    for k in range(isqrt(n)+2):
        if k*k<n and gcd(n,k)==1 and not isprime(n-k*k):
            r=n-k*k; d=next(d for d in range(2,r) if r%d==0); H.append((n,k,d)); break
    else: raise Exception(n)
assert M[-1]==1722 and len(M)==42, M
t=open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'Head.tmpl')).read()
t=t.replace("{ps}",str(ps)).replace("{P}",str(P)).replace("{FUEL}",str(FUEL)).replace("FUEL",str(FUEL)).replace("{M}",str(M))
t=t.replace('{", ".join(f"({a}, {b}, {c})" for a,b,c in H)}',", ".join(f"({a}, {b}, {c})" for a,b,c in H))
L=[t]
for i in range(NCH): L.append(f"theorem c{i} : rng6 {i*C} {C} = true := by decide +kernel")
L.append(f"""
theorem chunks : ∀ i < {NCH}, rng6 (i * {C}) {C} = true := by
  intro i hi
  interval_cases i
""" + "\n".join("  · exact c%d"%i for i in range(NCH)) + f"""

theorem main_iff : ∀ n ≤ {X}, (Erdos1141.Erdos1141Prop n ↔ n ∈ M) := by
  intro n hn
  constructor
  · intro hP
    rcases good_all {NCH} {C} (by norm_num) chunks small n (by norm_num; omega) with h | h
    · exact h
    · exact absurd hP h
  · intro h; exact allMem_spec M mem_ok n h

end S1141
""")
open(out,'w').write("\n".join(L)); print("hard",len(H),"chunks",NCH)
