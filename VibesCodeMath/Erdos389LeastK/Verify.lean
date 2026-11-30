module

public import VibesCodeMath.Erdos389LeastK.Solution

@[expose] public section

/-! Restates the claim of `Challenge.lean` word for word and checks that `Solution.lean` proves it,
using only the standard axioms (propext, Classical.choice, Quot.sound). It also checks that a second,
separately written version of the statement (with `0 < k` and a `let`) is equivalent to ours. -/

theorem erdos389_least_k_check :
    ∀ n : ℕ, 1 ≤ n → n ≤ 11 →
      IsLeast { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) }
        (([1, 5, 4, 207, 206, 2475, 984, 8171, 8170, 45144, 45143] : List ℕ).getD (n - 1) 0) :=
  erdos_389_least_k_up_to_eleven

#print axioms erdos389_least_k_check

namespace Erdos389LeastK

def second_translation : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 11 →
    let a : ℕ := [1, 5, 4, 207, 206, 2475, 984, 8171, 8170, 45144, 45143].getD (n - 1) 0
    IsLeast {k : ℕ | 0 < k ∧
      (∏ i ∈ Finset.range k, (n + i)) ∣ (∏ i ∈ Finset.range k, (n + k + i))} a

theorem equivalence : type_of% @erdos_389_least_k_up_to_eleven ↔ second_translation :=
  ⟨fun h n h1 h2 => h n h1 h2, fun h n h1 h2 => h n h1 h2⟩

theorem second_translation_holds : second_translation := equivalence.mp erdos_389_least_k_up_to_eleven

end Erdos389LeastK

#print axioms Erdos389LeastK.second_translation_holds
