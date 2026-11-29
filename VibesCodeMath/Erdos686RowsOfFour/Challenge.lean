module

public import Mathlib

@[expose] public section

/-! Challenge: the statement only. The proof is in `Solution.lean`. -/

/-- Erdős Problem 686, rows of four, square targets. Erdős asked whether every integer N ≥ 2 can be
written as N = (m+1)(m+2)⋯(m+k) / ((n+1)(n+2)⋯(n+k)) with k ≥ 2 and m ≥ n + k (same product and ratio
shape as formal-conjectures `Erdos686.erdos_686`). Here k = 4 and N = s² with 2 ≤ s ≤ 9, that is
N = 4, 9, 16, 25, 36, 49, 64, 81: none of them can be written this way. -/
theorem erdos_686_rows_of_four :
    ∀ s : ℕ, 2 ≤ s → s ≤ 9 → ¬ ∃ᵉ (n : ℕ) (m ≥ n + 4),
      ((s ^ 2 : ℕ) : ℚ) = (∏ i ∈ Finset.Icc 1 4, (m + i)) / (∏ i ∈ Finset.Icc 1 4, (n + i)) := by
  sorry
