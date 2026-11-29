module

public import VibesCodeMath.Erdos686LeastSquare.Solution

@[expose] public section

/-! Restates the claim of `Challenge.lean` word for word and checks that `Solution.lean` proves it,
using only the standard axioms (propext, Classical.choice, Quot.sound). It also checks that a second,
separately written version of the statement is equivalent to ours. -/

theorem erdos686_least_square_check :
    (∀ s : ℕ, 2 ≤ s → s < 2378 → ¬ ∃ᵉ (n : ℕ) (m ≥ n + 4),
      ((s ^ 2 : ℕ) : ℚ) = (∏ i ∈ Finset.Icc 1 4, (m + i)) / (∏ i ∈ Finset.Icc 1 4, (n + i))) ∧
    (∃ᵉ (n : ℕ) (m ≥ n + 4),
      ((2378 ^ 2 : ℕ) : ℚ) = (∏ i ∈ Finset.Icc 1 4, (m + i)) / (∏ i ∈ Finset.Icc 1 4, (n + i))) :=
  erdos_686_rows_of_four_least_square

#print axioms erdos686_least_square_check

namespace Erdos686LeastSquare

def second_translation : Prop :=
  let rep : ℕ → Prop := fun N =>
    ∃ n m : ℕ, n + 4 ≤ m ∧
      (N : ℚ) = (∏ i ∈ Finset.range 4, ((m : ℚ) + 1 + i)) / (∏ i ∈ Finset.range 4, ((n : ℚ) + 1 + i))
  (∀ N : ℕ, 1 < N → N < 2378 ^ 2 → IsSquare N → ¬ rep N) ∧ rep (2378 ^ 2)

lemma row_four (t : ℕ) :
    (((∏ i ∈ Finset.Icc 1 4, (t + i) : ℕ)) : ℚ) = ∏ i ∈ Finset.range 4, ((t : ℚ) + 1 + i) := by
  simp only [Finset.prod_Icc_succ_top (by decide : 1 ≤ 4), Finset.prod_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.prod_singleton,
    Finset.prod_range_succ, Finset.prod_range_zero]
  push_cast; ring

theorem equivalence : type_of% @erdos_686_rows_of_four_least_square ↔ second_translation := by
  simp only [second_translation, row_four]
  constructor
  · rintro ⟨h1, n, m, hm, h⟩
    refine ⟨?_, n, m, by omega, by exact_mod_cast h⟩
    rintro N hN1 hN2 ⟨s, rfl⟩ ⟨n', m', hm', h'⟩
    have hs2 : 2 ≤ s := by
      by_contra hc; interval_cases s <;> simp at hN1
    have hsB : s < 2378 := by nlinarith
    exact h1 s hs2 hsB ⟨n', m', by omega, by rw [← sq] at h'; exact_mod_cast h'⟩
  · rintro ⟨h1, n, m, hm, h⟩
    refine ⟨?_, n, m, by omega, by exact_mod_cast h⟩
    rintro s hs hsB ⟨n', m', hm', h'⟩
    refine h1 (s ^ 2) (by nlinarith) (by nlinarith) ⟨s, sq s⟩ ⟨n', m', by omega, ?_⟩
    exact_mod_cast h'

theorem second_translation_holds : second_translation := equivalence.mp erdos_686_rows_of_four_least_square

end Erdos686LeastSquare

#print axioms Erdos686LeastSquare.second_translation_holds
