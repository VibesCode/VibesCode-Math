module

public import Mathlib

@[expose] public section

/-! Challenge: the statement only. The proof is in `Solution.lean`. -/

/-!
Erdős Problem 686, rows of four, square targets: the least square is 2378².

Erdős asked whether every integer N ≥ 2 can be written as
  N = (m+1)(m+2)⋯(m+k) / ((n+1)(n+2)⋯(n+k))  with k ≥ 2 and m ≥ n + k
(formal-conjectures `Erdos686.erdos_686`, same product and ratio shape).

The claim, for blocks of length k = 4 and square targets N = s²:
(1) no s with 2 ≤ s < 2378 works, and
(2) s = 2378 works (n = 32, m = 1679: 1680·1681·1682·1683 = 2378² · 33·34·35·36).
-/

theorem erdos_686_rows_of_four_least_square :
    (∀ s : ℕ, 2 ≤ s → s < 2378 → ¬ ∃ᵉ (n : ℕ) (m ≥ n + 4),
      ((s ^ 2 : ℕ) : ℚ) = (∏ i ∈ Finset.Icc 1 4, (m + i)) / (∏ i ∈ Finset.Icc 1 4, (n + i))) ∧
    (∃ᵉ (n : ℕ) (m ≥ n + 4),
      ((2378 ^ 2 : ℕ) : ℚ) = (∏ i ∈ Finset.Icc 1 4, (m + i)) / (∏ i ∈ Finset.Icc 1 4, (n + i))) := by
  sorry
