module

public import FormalConjectures.ErdosProblems.«1148»

@[expose] public section

/-! Challenge: the statement only. The proof is in `Solution.lean`. -/

/-!
Erdős Problem 1148, every n up to one million.

formal-conjectures `Erdos1148.Erdos1148Prop n` says n = x² + y² − z² (natural numbers, truncated
subtraction) with x², y², z² ≤ n. This statement lists exactly which n ≤ 1,000,000 fail it:
the 77 numbers of OEIS A390380, the largest being 6563. The definition is used unchanged.
-/

theorem erdos_1148_exceptions_up_to_million :
    ∀ n : ℕ, n ≤ 1000000 → (¬ Erdos1148.Erdos1148Prop n ↔ n ∈ ([3, 6, 11, 15, 22, 27, 35, 38, 42, 55,
      59, 66, 78, 83, 87, 95, 110, 118, 123, 131, 143, 150, 187, 210, 222, 227, 255, 262, 266, 278,
      299, 303, 323, 326, 395, 402, 447, 483, 502, 551, 563, 590, 618, 635, 678, 735, 755, 838, 843,
      867, 902, 930, 942, 1003, 1007, 1034, 1091, 1162, 1190, 1295, 1326, 1482, 1523, 1770, 1790,
      2067, 2103, 2407, 2483, 2598, 2782, 3422, 3495, 4686, 5447, 5727, 6563] : List ℕ)) := by
  sorry
