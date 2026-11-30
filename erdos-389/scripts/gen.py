import sys, json, os
HERE=os.path.dirname(os.path.abspath(__file__))
sys.set_int_max_str_digits(0)
N=int(sys.argv[1]); out=sys.argv[2]; K=int(sys.argv[3])
A=[0,1,5,4,207,206,2475,984,8171,8170,45144,45143]
cert={int(a):b for a,b in json.load(open('certs.json')).items()}
PL=sorted(set(p for n in range(1,N+1) for p in cert[n]))
L=["import Mathlib","",open(os.path.join(HERE,'core.lean')).read().replace("end S389\n",""),"",
   f"def PL : List ℕ := {PL}","def M : ℕ := maskOf PL",
   "theorem allPr : PL.all isPr = true := by decide +kernel",
   """theorem hM : ∀ p, M.testBit p = true → p.Prime := fun p h =>
  isPr_spec (List.all_eq_true.mp allPr p ((tb_maskOf PL p).mp h))""",""]
for n in range(1,N+1):
    a=A[n]; c=cert[n]; assert len(c)==a-1
    chunks=[]
    for s in range(0,a-1,K):
        part=c[s:s+K]; C=sum(p<<(16*j) for j,p in enumerate(part))
        chunks.append((1+s,len(part),C))
    for j,(st,ln,C) in enumerate(chunks):
        L.append(f"theorem c{n}_{j} : chk {n} M {st} {C} {ln} = true := by decide +kernel")
    L.append(f"theorem ex{n} : pk ({n} + {a}) {a} 17 % pk {n} {a} 17 = 0 := by decide +kernel")
    body=[f"theorem low{n} : ∀ k, 1 ≤ k → k < {a} → ¬ (∏ i ∈ range k, ({n} + i) ∣ ∏ i ∈ range k, ({n} + k + i)) := by",
          "  intro k h1 h2"]
    if not chunks:
        body.append("  omega")
    else:
        body.append(f"  have hb : {n} + 2 * k - 1 < 2 ^ 17 := by norm_num; omega")
        ends=[st+ln for st,ln,_ in chunks]
        if len(chunks)==1:
            st,ln,_=chunks[0]
            body.append(f"  exact chk_spec (by norm_num) hM {ln} {st} _ c{n}_0 k (by omega) (by omega) hb")
        else:
            body.append("  rcases (show " + " ∨ ".join(f"k < {e}" if i==0 else f"({ends[i-1]} ≤ k ∧ k < {e})" for i,e in enumerate(ends)) + " by omega) with " + " | ".join("h" for _ in ends))
            for j,(st,ln,_) in enumerate(chunks):
                body.append(f"  · exact chk_spec (by norm_num) hM {ln} {st} _ c{n}_{j} k (by omega) (by omega) hb")
    L+=body
    L.append(f"""theorem least{n} : IsLeast {{k | 1 ≤ k ∧ ∏ i ∈ range k, ({n} + i) ∣ ∏ i ∈ range k, ({n} + k + i)}} {a} :=
  ⟨⟨by norm_num, exist_spec (by norm_num) ex{n}⟩, fun k ⟨hk1, hk⟩ => by
    by_contra hlt; push Not at hlt; exact low{n} k hk1 hlt hk⟩
""")
alist=", ".join(str(A[n]) for n in range(1,N+1))
L.append(f"""theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ {N} → IsLeast {{k | 1 ≤ k ∧ ∏ i ∈ range k, (n + i) ∣ ∏ i ∈ range k, (n + k + i)}} (([{alist}] : List ℕ).getD (n - 1) 0) := by
  intro n h1 h2
  interval_cases n
""" + "\n".join(f"  · exact least{n}" for n in range(1,N+1)) + "\n\nend S389\n")
open(out,'w').write("\n".join(L)); print("primes",len(PL))
