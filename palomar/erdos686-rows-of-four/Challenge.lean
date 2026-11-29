module

public import Mathlib

@[expose] public section

/-!
Erdős Problem 686, rows of four, square targets.

Erdős asked whether every integer N ≥ 2 can be written as
  N = (m+1)(m+2)⋯(m+k) / ((n+1)(n+2)⋯(n+k))  with k ≥ 2 and m ≥ n + k
(formal-conjectures `Erdos686.erdos_686`, same product and ratio shape).

The claim: for k = 4 and every square target N = s² with 2 ≤ s ≤ 9
(N = 4, 9, 16, 25, 36, 49, 64, 81) there is no such representation.
-/

theorem erdos_686_rows_of_four :
    ∀ s : ℕ, 2 ≤ s → s ≤ 9 → ¬ ∃ᵉ (n : ℕ) (m ≥ n + 4),
      ((s ^ 2 : ℕ) : ℚ) = (∏ i ∈ Finset.Icc 1 4, (m + i)) / (∏ i ∈ Finset.Icc 1 4, (n + i)) := by
  sorry
