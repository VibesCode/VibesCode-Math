module

public import Mathlib

@[expose] public section

/-!
# Erdős 686, rows of four: no square target from 4 to 81

A row of four folds into a square minus one: (t+1)(t+2)(t+3)(t+4) = (t² + 5t + 5)² − 1.
So N = s² turns the equation into s²(V² − 1) = U² − 1, that is (sV − U)(sV + U) = s² − 1.
Then 1 ≤ sV − U < s and 2sV ≤ s² + s − 2, which is impossible once V ≥ 5 and s ≤ 9.
-/
/-- The fold, over the integers: if `s² (V² − 1) = U² − 1` with `2 ≤ s ≤ 9`, `V ≥ 5`, `U ≥ 0`,
we reach a contradiction. With `d = sV − U` we get `d (sV + U) = s² − 1`, so `1 ≤ d < s` and
`2sV ≤ s² + s − 2`, impossible when `V ≥ 5` and `s ≤ 9`. -/
lemma fold_key (s U V : ℤ) (hs : 2 ≤ s) (hs9 : s ≤ 9) (hV : 5 ≤ V) (hU : 0 ≤ U)
    (h : s ^ 2 * (V ^ 2 - 1) = U ^ 2 - 1) : False := by
  have hsV : 0 < s * V := by positivity
  have hd : 0 < s * V - U := by
    by_contra hc
    push Not at hc
    have h1 : s * V ≤ U := by linarith
    have h2 : (s * V) ^ 2 ≤ U ^ 2 := by nlinarith
    nlinarith
  have hde : (s * V - U) * (s * V + U) = s ^ 2 - 1 := by linear_combination h
  have hpos : 0 < s * V + U := by linarith
  have hle : s * V - U ≤ s * V + U := by linarith
  have hsq : (s * V - U) ^ 2 < s ^ 2 := by nlinarith
  have hds : s * V - U < s := by nlinarith
  have he : s * V + U ≤ s ^ 2 - 1 := by nlinarith
  nlinarith

/-- A row of four folds into a square minus one. -/
lemma fold_four (t : ℕ) :
    ((t : ℤ) + 1) * (t + 2) * (t + 3) * (t + 4) = ((t : ℤ) ^ 2 + 5 * t + 5) ^ 2 - 1 := by
  ring

/-- Erdős Problem 686 with k = 4: no square target N = s², 2 ≤ s ≤ 9, is a ratio of two rows of four
consecutive integers with m ≥ n + 4. -/
theorem erdos_686_rows_of_four :
    ∀ s : ℕ, 2 ≤ s → s ≤ 9 → ¬ ∃ᵉ (n : ℕ) (m ≥ n + 4),
      ((s ^ 2 : ℕ) : ℚ) = (∏ i ∈ Finset.Icc 1 4, (m + i)) / (∏ i ∈ Finset.Icc 1 4, (n + i)) := by
  intro s hs hs9 ⟨n, m, _hm, h⟩
  simp only [Finset.prod_Icc_succ_top (by decide : 1 ≤ 4), Finset.prod_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.prod_singleton] at h
  rw [eq_div_iff (by positivity)] at h
  have hn : s ^ 2 * ((n + 1) * (n + (1 + 1)) * (n + (2 + 1)) * (n + (3 + 1))) =
      (m + 1) * (m + (1 + 1)) * (m + (2 + 1)) * (m + (3 + 1)) := by
    exact_mod_cast h
  have hz : ((s : ℤ) ^ 2) * (((n : ℤ) + 1) * (n + 2) * (n + 3) * (n + 4)) =
      ((m : ℤ) + 1) * (m + 2) * (m + 3) * (m + 4) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hn
    push_cast at this
    linear_combination this
  rw [fold_four, fold_four] at hz
  refine fold_key (s : ℤ) ((m : ℤ) ^ 2 + 5 * m + 5) ((n : ℤ) ^ 2 + 5 * n + 5)
    (by exact_mod_cast hs) (by exact_mod_cast hs9) (by nlinarith) (by positivity) ?_
  linarith
