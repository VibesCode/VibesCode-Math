module

public import VibesCodeMath.Erdos686RowsOfFour.Solution

@[expose] public section

/-! Restates the claim of `Challenge.lean` word for word and checks that `Solution.lean` proves it,
using only the standard axioms (propext, Classical.choice, Quot.sound). It also checks that a second,
separately written version of the statement (the eight squares listed one by one, products over
`Finset.range 4`, written ratio = N) is equivalent to ours. -/

theorem erdos686_rows_of_four_check :
    ∀ s : ℕ, 2 ≤ s → s ≤ 9 → ¬ ∃ᵉ (n : ℕ) (m ≥ n + 4),
      ((s ^ 2 : ℕ) : ℚ) = (∏ i ∈ Finset.Icc 1 4, (m + i)) / (∏ i ∈ Finset.Icc 1 4, (n + i)) :=
  erdos_686_rows_of_four

#print axioms erdos686_rows_of_four_check

namespace Erdos686RowsOfFour
def second_translation : Prop :=
  ∀ s ∈ ({4, 9, 16, 25, 36, 49, 64, 81} : Finset ℕ),
    ¬ ∃ n m : ℕ, n + 4 ≤ m ∧
      (∏ i ∈ Finset.range 4, (m + 1 + i) : ℚ) / (∏ i ∈ Finset.range 4, (n + 1 + i) : ℚ) = (s : ℚ)

/-- The two ways of writing a row of four agree. -/
lemma row_four (m : ℕ) :
    (((∏ i ∈ Finset.Icc 1 4, (m + i) : ℕ)) : ℚ) = ∏ i ∈ Finset.range 4, ((m : ℚ) + 1 + i) := by
  simp only [Finset.prod_Icc_succ_top (by decide : 1 ≤ 4), Finset.prod_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.prod_singleton,
    Finset.prod_range_succ, Finset.prod_range_zero]
  push_cast
  ring

theorem equivalence : type_of% @erdos_686_rows_of_four ↔ second_translation := by
  unfold second_translation
  have key : ∀ N n m : ℕ,
      ((N : ℚ) = ((∏ i ∈ Finset.Icc 1 4, (m + i) : ℕ) : ℚ) / ((∏ i ∈ Finset.Icc 1 4, (n + i) : ℕ) : ℚ)) ↔
      ((∏ i ∈ Finset.range 4, ((m : ℚ) + 1 + i)) / (∏ i ∈ Finset.range 4, ((n : ℚ) + 1 + i)) = (N : ℚ)) := by
    intro N n m
    rw [row_four, row_four, eq_comm]
  constructor
  · intro h s hs hex
    obtain ⟨n, m, hm, he⟩ := hex
    have hs' : ∃ t, 2 ≤ t ∧ t ≤ 9 ∧ t ^ 2 = s := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩,
        ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩]
    obtain ⟨t, h2, h9, rfl⟩ := hs'
    exact h t h2 h9 ⟨n, m, hm, (key _ n m).2 he⟩
  · intro h t h2 h9 hex
    obtain ⟨n, m, hm, he⟩ := hex
    exact h (t ^ 2) (by interval_cases t <;> simp) ⟨n, m, hm, (key _ n m).1 he⟩

theorem second_translation_holds : second_translation := equivalence.mp erdos_686_rows_of_four

end Erdos686RowsOfFour

#print axioms Erdos686RowsOfFour.second_translation_holds
