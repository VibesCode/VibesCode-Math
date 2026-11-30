# Writes the piece files. The published copies in VibesCodeMathLarge/Erdos1056UpTo16 add the module header
# (module / public import / @[expose] public section); the proof text is the same.
import os
HERE=os.path.dirname(os.path.abspath(__file__))
import sys, os
p=169916011
bs=[1309628,18412282,44736403,44831452,46789288,57243055,59449243,86843188,108076991,108853378,111309734,121283196,129898422,144445797,145598173,151727984,157387060]
PER=int(sys.argv[2]); out=sys.argv[1]
rows=[tuple(map(int,l.split())) for l in open(os.path.join(HERE,'pieces.txt')) if l.strip()]
os.makedirs(out+'/lib',exist_ok=True)
for f in os.listdir(out+'/lib'): os.remove(out+'/lib/'+f)
open(out+'/lib/Core.lean','w').write(open(os.path.join(HERE,'Core.lean')).read())
nfiles=(len(rows)+PER-1)//PER
for fi in range(nfiles):
    L=["import VibesCodeMathLarge.Erdos1056UpTo16.Core","","namespace W16",""]
    for i in range(fi*PER,min(len(rows),(fi+1)*PER)):
        j,x,y,r=rows[i]; Lm=(y-x)//8; rr=(y-x)%8
        L.append(f"theorem piece{i} : (∏ t ∈ Finset.Ico {x} {y}, t) % {p} = {r} := by\n  rw [piece_eq {p} {x} {Lm} {rr} {y} rfl]; decide +kernel\n")
    L.append("end W16\n")
    open(out+f'/lib/P{fi:02d}.lean','w').write("\n".join(L))
M=["import Mathlib","import FormalConjectures.ErdosProblems.«1056»","import VibesCodeMathLarge.Erdos1056UpTo16.Core"]+[f"import VibesCodeMathLarge.Erdos1056UpTo16.P{fi:02d}" for fi in range(nfiles)]+["","namespace W16",""]
K=len(bs)-1
for j in range(K):
    a,c=bs[j],bs[j+1]
    pcs=[(i,x,y) for i,(jj,x,y,r) in enumerate(rows) if jj==j]
    steps=[f"split {p} {x} {y} {c} (by norm_num) (by norm_num), piece{i}" for (i,x,y) in pcs[:-1]]+[f"piece{pcs[-1][0]}"]
    M.append(f"theorem iv{j} : (∏ x ∈ Finset.Ico {a} {c}, x) ≡ 1 [MOD {p}] := by\n  unfold Nat.ModEq\n  rw [{', '.join(steps)}]\n")
lst=", ".join(map(str,bs)); ivs="\n".join(f"  · exact iv{j}" for j in range(K))
M.append(f"""def B (j : ℕ) : ℕ := [{lst}].getD j 0

lemma B_lt : ∀ j < {K}, B j < B (j + 1) := by decide

lemma B_iv : ∀ j < {K}, (∏ x ∈ Finset.Ico (B j) (B (j + 1)), x) ≡ 1 [MOD {p}] := by
  intro j hj
  interval_cases j
{ivs}

end W16

open W16 in
theorem solution : type_of% @erdos_1056_up_to_sixteen := by
  intro k hk2 hkK
  refine ⟨{p}, by norm_num, fun i => B i.val, ?_, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    simpa using B_lt i.val (by omega)
  · intro i
    have hv : ((i.castSucc + 1 : Fin (k + 1)) : ℕ) = i.val + 1 := by
      rw [Fin.val_add, Fin.val_castSucc, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [hv, Fin.val_castSucc]
    exact B_iv i.val (by omega)
""")
open(out+'/Main.lean','w').write("\n".join(M)); print("files",nfiles)
