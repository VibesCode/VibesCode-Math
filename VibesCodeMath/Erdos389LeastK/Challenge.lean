module

public import Mathlib

@[expose] public section

/-! Challenge: the statement only. The proof is in `Solution.lean`. -/

/-!
Erdős Problem 389, the least k for each n from 1 to 11.

formal-conjectures `Erdos389.erdos_389.variants.mehta_four` states that 207 is the least k ≥ 1 with
n(n+1)⋯(n+k−1) ∣ (n+k)⋯(n+2k−1) for n = 4, in exactly this IsLeast form. This statement does the same
for every n from 1 to 11, with the values computed by Bhavik Mehta (OEIS A375071, shifted by one).
-/

theorem erdos_389_least_k_up_to_eleven :
    ∀ n : ℕ, 1 ≤ n → n ≤ 11 →
      IsLeast { k | 1 ≤ k ∧ ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i) }
        (([1, 5, 4, 207, 206, 2475, 984, 8171, 8170, 45144, 45143] : List ℕ).getD (n - 1) 0) := by
  sorry
