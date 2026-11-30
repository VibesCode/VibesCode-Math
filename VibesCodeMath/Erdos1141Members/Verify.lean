module

public import VibesCodeMath.Erdos1141Members.Solution

@[expose] public section

/-! Restates the claim of `Challenge.lean` word for word and checks that `Solution.lean` proves it,
using only the standard axioms (propext, Classical.choice, Quot.sound). It also checks that a second,
separately written version of the statement (with `Nat.gcd` and a `Finset`) is equivalent to ours. -/

theorem erdos1141_members_check :
    ∀ n : ℕ, n ≤ 1000000 → (Erdos1141.Erdos1141Prop n ↔ n ∈ ([0, 3, 4, 6, 8, 12, 14, 18, 20, 24, 30,
      32, 38, 42, 48, 54, 60, 62, 68, 72, 80, 84, 90, 98, 108, 110, 132, 138, 140, 150, 180, 182,
      198, 252, 318, 360, 398, 468, 570, 572, 930, 1722] : List ℕ)) :=
  erdos_1141_members_up_to_million

#print axioms erdos1141_members_check

namespace Erdos1141Members

def second_translation : Prop :=
  ∀ n : ℕ, n ≤ 1000000 →
    ((∀ k : ℕ, k ^ 2 < n → Nat.gcd n k = 1 → Nat.Prime (n - k ^ 2)) ↔
      n ∈ ({0, 3, 4, 6, 8, 12, 14, 18, 20, 24, 30, 32, 38, 42, 48, 54, 60, 62, 68, 72, 80,
        84, 90, 98, 108, 110, 132, 138, 140, 150, 180, 182, 198, 252, 318, 360, 398, 468,
        570, 572, 930, 1722} : Finset ℕ))

theorem equivalence : type_of% @erdos_1141_members_up_to_million ↔ second_translation := by
  unfold second_translation Erdos1141.Erdos1141Prop
  refine forall_congr' fun n => imp_congr_right fun _ => ?_
  simp only [Nat.coprime_iff_gcd_eq_one, List.mem_cons, List.not_mem_nil, Finset.mem_insert,
    Finset.mem_singleton, or_false]

theorem second_translation_holds : second_translation := equivalence.mp erdos_1141_members_up_to_million

end Erdos1141Members

#print axioms Erdos1141Members.second_translation_holds
