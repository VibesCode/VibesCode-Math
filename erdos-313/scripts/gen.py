import os
HERE=os.path.dirname(os.path.abspath(__file__))
import json
from sympy import factorint
d=json.load(open(os.path.join(HERE,'certs.json')))
certs={int(k):v for k,v in d['certs'].items()}
nums=[2,6,42,1806,47058,2214502422,52495396602,5998279018951962402,8490421583559688410706771261086,
      35979351189199316534587473905773572006,2318487344461212044808266715505249967391337588451045543300838]
Ps={n:sorted(factorint(n)) for n in nums}
allp=sorted(set(p for n in nums for p in Ps[n]) | set(q for p in certs for q in certs[p][1]) | set(certs))
L=["import Mathlib","import FormalConjectures.ErdosProblems.«313»","",open(os.path.join(HERE,'core.lean')).read().replace("end S313\n",""),""]
def nm(p): return f"pr{p}"
for p in allp:
    if p in certs: continue
    L.append(f"theorem {nm(p)} : Nat.Prime {p} := by norm_num")
for p in sorted(certs):
    a,Q=certs[p]
    L.append(f"theorem ok{p} : luc {p} {a} {Q} = true := by decide +kernel")
    L.append(f"theorem {nm(p)} : Nat.Prime {p} := luc_spec ok{p} (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]; exact ⟨{', '.join(nm(q) for q in Q)}⟩)")
for n in nums:
    P=Ps[n]; Ps_lit="{"+", ".join(map(str,P))+"}"
    L.append(f"""theorem ppn{n} : Erdos313.IsPrimaryPseudoperfect {n} :=
  ⟨{Ps_lit}, by norm_num, ⟨{P[0]}, by simp⟩, by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with {' | '.join('rfl' for _ in P)}
""" + "\n".join(f"    · exact {nm(p)}" for p in P) + """,
    by norm_num [Finset.sum_insert]⟩""")
L.append(f"""theorem main : 11 ≤ Set.encard {{n | Erdos313.IsPrimaryPseudoperfect n}} := by
  let S : Finset ℕ := {{{', '.join(map(str,nums))}}}
  have hS : (↑S : Set ℕ) ⊆ {{n | Erdos313.IsPrimaryPseudoperfect n}} := by
    intro x hx
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with {' | '.join('rfl' for _ in nums)}
""" + "\n".join(f"    · exact ppn{n}" for n in nums) + """
  calc (11 : ℕ∞)
      = ((S.card : ℕ) : ℕ∞) := by decide
    _ = (↑S : Set ℕ).encard := (Set.encard_coe_eq_coe_finsetCard S).symm
    _ ≤ Set.encard {n | Erdos313.IsPrimaryPseudoperfect n} := Set.encard_le_encard hS

end S313
""")
open('Main.lean','w').write("\n".join(L))
