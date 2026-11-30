module

public import VibesCodeMathLarge.Erdos1056UpTo16.Solution

@[expose] public section

/-! Restates the claim of `Challenge.lean` word for word and checks that `Solution.lean` proves it,
using only the standard axioms (propext, Classical.choice, Quot.sound). It also checks that a second,
separately written version of the statement (boundaries as a function on ℕ) is equivalent to ours. -/

theorem erdos1056_up_to_sixteen_check :
    ∀ k : ℕ, 2 ≤ k → k ≤ 16 → ∃ (p : ℕ) (_ : p.Prime) (b : Fin (k + 1) → ℕ) (_ : StrictMono b),
      Erdos1056.AllModProdEqualsOne p b :=
  erdos_1056_up_to_sixteen

#print axioms erdos1056_up_to_sixteen_check

namespace Erdos1056UpTo16

def second_translation : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 16 →
    ∃ p : ℕ, p.Prime ∧ ∃ b : ℕ → ℕ, 1 ≤ b 0 ∧ StrictMono b ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ k →
        (∏ n ∈ Finset.Ico (b (i - 1)) (b i), n : ℕ) ≡ 1 [MOD p]

lemma castSucc_add_one_val {k : ℕ} (i : Fin k) :
    ((i.castSucc + 1 : Fin (k + 1)) : ℕ) = i.val + 1 := by
  rw [Fin.val_add, Fin.val_castSucc, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]

theorem equivalence : type_of% @erdos_1056_up_to_sixteen ↔ second_translation := by
  constructor
  · intro h k hk hk16
    obtain ⟨p, hp, b, hb, hm⟩ := h k hk hk16
    refine ⟨p, hp, fun i => if hi : i ≤ k then b ⟨i, by omega⟩ else b ⟨k, by omega⟩ + (i - k), ?_, ?_, ?_⟩
    · -- b 0 ≥ 1: otherwise the first product is 0
      simp only [Nat.zero_le, dite_true]
      by_contra h0
      have hc : b (Fin.castSucc (⟨0, by omega⟩ : Fin k)) = 0 := by
        show b ⟨0, by omega⟩ = 0; omega
      have hlt : b (Fin.castSucc (⟨0, by omega⟩ : Fin k)) < b (Fin.castSucc ⟨0, by omega⟩ + 1) :=
        hb (by rw [Fin.lt_def, castSucc_add_one_val]; simp)
      have hm0 := hm ⟨0, by omega⟩
      rw [Finset.prod_eq_zero (i := 0) (Finset.mem_Ico.mpr ⟨by rw [hc], by omega⟩) rfl] at hm0
      unfold Nat.ModEq at hm0
      rw [Nat.zero_mod, Nat.mod_eq_of_lt hp.one_lt] at hm0
      exact absurd hm0 (by decide)
    · intro x y hxy
      simp only
      split_ifs with hx hy hy
      · exact hb (by simp [Fin.lt_def]; omega)
      · have := hb.monotone (show (⟨x, by omega⟩ : Fin (k + 1)) ≤ ⟨k, by omega⟩ by simp [Fin.le_def]; omega)
        omega
      · omega
      · omega
    · intro i hi1 hik
      have := hm ⟨i - 1, by omega⟩
      have hv := castSucc_add_one_val (⟨i - 1, by omega⟩ : Fin k)
      have e1 : (Fin.castSucc (⟨i - 1, by omega⟩ : Fin k)) = ⟨i - 1, by omega⟩ := rfl
      have e2 : (Fin.castSucc (⟨i - 1, by omega⟩ : Fin k) + 1) = ⟨i, by omega⟩ := Fin.ext (by rw [hv]; simp; omega)
      rw [e2, e1] at this
      simpa [show i - 1 ≤ k by omega, hik] using this
  · intro h k hk hk16
    obtain ⟨p, hp, b, _hb0, hb, hm⟩ := h k hk hk16
    refine ⟨p, hp, fun j => b j.val, fun x y hxy => hb hxy, ?_⟩
    intro i
    have := hm (i.val + 1) (by omega) (by omega)
    simpa [castSucc_add_one_val] using this

theorem second_translation_holds : second_translation := equivalence.mp erdos_1056_up_to_sixteen

end Erdos1056UpTo16

#print axioms Erdos1056UpTo16.second_translation_holds
