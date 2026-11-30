module

public import FormalConjectures.ErdosProblems.«1141»

@[expose] public section

/-! Challenge: the statement only. The proof is in `Solution.lean`. -/

/-!
Erdős Problem 1141, every n up to one million.

formal-conjectures `Erdos1141.Erdos1141Prop n` says n − k² is prime for every k with k² < n and
gcd(n, k) = 1. This statement lists exactly which n ≤ 1,000,000 have it: 0 (vacuously) and the
41 numbers of OEIS A214583, the largest being 1722. The definition is used unchanged.
-/

theorem erdos_1141_members_up_to_million :
    ∀ n : ℕ, n ≤ 1000000 → (Erdos1141.Erdos1141Prop n ↔ n ∈ ([0, 3, 4, 6, 8, 12, 14, 18, 20, 24, 30,
      32, 38, 42, 48, 54, 60, 62, 68, 72, 80, 84, 90, 98, 108, 110, 132, 138, 140, 150, 180, 182,
      198, 252, 318, 360, 398, 468, 570, 572, 930, 1722] : List ℕ)) := by
  sorry
