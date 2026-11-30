module

public import VibesCodeMath.Erdos1148Exceptions.Solution

@[expose] public section

/-! Restates the claim of `Challenge.lean` word for word and checks that `Solution.lean` proves it,
using only the standard axioms (propext, Classical.choice, Quot.sound). It also checks that a second,
separately written version of the statement (in ℤ) is equivalent to ours. -/

theorem erdos1148_exceptions_check :
    ∀ n : ℕ, n ≤ 1000000 → (¬ Erdos1148.Erdos1148Prop n ↔ n ∈ ([3, 6, 11, 15, 22, 27, 35, 38, 42, 55,
      59, 66, 78, 83, 87, 95, 110, 118, 123, 131, 143, 150, 187, 210, 222, 227, 255, 262, 266, 278,
      299, 303, 323, 326, 395, 402, 447, 483, 502, 551, 563, 590, 618, 635, 678, 735, 755, 838, 843,
      867, 902, 930, 942, 1003, 1007, 1034, 1091, 1162, 1190, 1295, 1326, 1482, 1523, 1770, 1790,
      2067, 2103, 2407, 2483, 2598, 2782, 3422, 3495, 4686, 5447, 5727, 6563] : List ℕ)) :=
  erdos_1148_exceptions_up_to_million

#print axioms erdos1148_exceptions_check

namespace Erdos1148Exceptions

def second_translation : Prop :=
  ∀ n : ℕ, n ≤ 1000000 →
    ((¬ ∃ x y z : ℕ, x ^ 2 ≤ n ∧ y ^ 2 ≤ n ∧ z ^ 2 ≤ n ∧
        (n : ℤ) = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 - (z : ℤ) ^ 2) ↔
      n ∈ ({3, 6, 11, 15, 22, 27, 35, 38, 42, 55, 59, 66, 78, 83, 87, 95, 110, 118, 123, 131, 143, 150, 187, 210, 222, 227, 255, 262, 266, 278, 299, 303, 323, 326, 395, 402, 447, 483, 502, 551, 563, 590, 618, 635, 678, 735, 755, 838, 843, 867, 902, 930, 942, 1003, 1007, 1034, 1091, 1162, 1190, 1295, 1326, 1482, 1523, 1770, 1790, 2067, 2103, 2407, 2483, 2598, 2782, 3422, 3495, 4686, 5447, 5727, 6563} : Finset ℕ))

lemma prop_iff (n : ℕ) : Erdos1148.Erdos1148Prop n ↔ ∃ x y z : ℕ, x ^ 2 ≤ n ∧ y ^ 2 ≤ n ∧ z ^ 2 ≤ n ∧
    (n : ℤ) = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 - (z : ℤ) ^ 2 := by
  constructor
  · rintro ⟨x, y, z, he, hx, hy, hz⟩
    refine ⟨x, y, z, hx, hy, hz, ?_⟩
    rcases le_or_gt (z ^ 2) (x ^ 2 + y ^ 2) with h | h
    · rw [he]; push_cast [h]; ring
    · have h0 : n = 0 := by rw [he]; omega
      subst h0
      have : z = 0 := by nlinarith [Nat.zero_le z]
      subst this; simp at h
  · rintro ⟨x, y, z, hx, hy, hz, he⟩
    refine ⟨x, y, z, ?_, hx, hy, hz⟩
    have : (z : ℤ) ^ 2 ≤ (x : ℤ) ^ 2 + (y : ℤ) ^ 2 := by have := Int.natCast_nonneg n; linarith
    have h' : z ^ 2 ≤ x ^ 2 + y ^ 2 := by exact_mod_cast this
    have : ((n : ℕ) : ℤ) = ((x ^ 2 + y ^ 2 - z ^ 2 : ℕ) : ℤ) := by push_cast [h']; linarith
    exact_mod_cast this

theorem equivalence : type_of% @erdos_1148_exceptions_up_to_million ↔ second_translation := by
  unfold second_translation
  refine forall_congr' fun n => imp_congr_right fun _ => ?_
  rw [prop_iff]
  simp only [List.mem_cons, List.not_mem_nil, Finset.mem_insert, Finset.mem_singleton, or_false]

theorem second_translation_holds : second_translation := equivalence.mp erdos_1148_exceptions_up_to_million

end Erdos1148Exceptions

#print axioms Erdos1148Exceptions.second_translation_holds
