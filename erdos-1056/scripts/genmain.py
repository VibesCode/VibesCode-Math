import sys,subprocess
p=int(sys.argv[1]); bs=list(map(int,sys.argv[2].split(','))); K=len(bs)-1; tag=sys.argv[3]
body=subprocess.run(['python3','gen.py',str(p),sys.argv[2],tag],capture_output=True,text=True).stdout
body=body.replace(f"end W{tag}\n","")
lst=", ".join(map(str,bs))
ivs="\n".join(f"  · exact iv{j}" for j in range(K))
body+=f"""
def B (j : ℕ) : ℕ := [{lst}].getD j 0

lemma B_lt : ∀ j < {K}, B j < B (j + 1) := by decide

lemma B_iv : ∀ j < {K}, (∏ x ∈ Finset.Ico (B j) (B (j + 1)), x) ≡ 1 [MOD {p}] := by
  intro j hj
  interval_cases j
{ivs}

end W{tag}

open W{tag} in
theorem solution : type_of% @{sys.argv[4]} := by
  intro k hk2 hkK
  refine ⟨{p}, by norm_num, fun i => B i.val, ?_, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    simpa using B_lt i.val (by omega)
  · intro i
    have hv : ((i.castSucc + 1 : Fin (k + 1)) : ℕ) = i.val + 1 := by
      rw [Fin.val_add, Fin.val_castSucc, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [hv, Fin.val_castSucc]
    exact B_iv i.val (by omega)
"""
print("import Mathlib\nimport FormalConjectures.ErdosProblems.«1056»\n\n"+body)
