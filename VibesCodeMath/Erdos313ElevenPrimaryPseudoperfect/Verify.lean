module

public import VibesCodeMath.Erdos313ElevenPrimaryPseudoperfect.Solution

@[expose] public section

/-! Restates the claim of `Challenge.lean` word for word and checks that `Solution.lean` proves it,
using only the standard axioms (propext, Classical.choice, Quot.sound). It also checks that a second,
separately written version of the statement (a `Finset` of 11 numbers instead of `Set.encard`) is equivalent to ours. -/

theorem erdos313_eleven_check :
    11 ≤ Set.encard {n | Erdos313.IsPrimaryPseudoperfect n} :=
  erdos_313_at_least_eleven_primary_pseudoperfect

#print axioms erdos313_eleven_check

namespace Erdos313ElevenPrimaryPseudoperfect

def second_translation : Prop :=
  ∃ S : Finset ℕ, 11 ≤ S.card ∧ ∀ m ∈ S, 2 ≤ m ∧
    ∃ P : Finset ℕ, P.Nonempty ∧ (∀ p ∈ P, p.Prime) ∧
      ∑ p ∈ P, (1 : ℚ) / (p : ℚ) = 1 - 1 / (m : ℚ)

lemma ppn_iff (m : ℕ) : Erdos313.IsPrimaryPseudoperfect m ↔ (2 ≤ m ∧
    ∃ P : Finset ℕ, P.Nonempty ∧ (∀ p ∈ P, p.Prime) ∧ ∑ p ∈ P, (1 : ℚ) / (p : ℚ) = 1 - 1 / (m : ℚ)) := by
  constructor
  · rintro ⟨P, h1, h2, h3, h4⟩; exact ⟨h1, P, h2, h3, h4⟩
  · rintro ⟨h1, P, h2, h3, h4⟩; exact ⟨P, h1, h2, h3, h4⟩

theorem equivalence : type_of% @erdos_313_at_least_eleven_primary_pseudoperfect ↔ second_translation := by
  unfold second_translation
  constructor
  · intro h
    obtain ⟨t, hts, htc⟩ := Set.exists_subset_encard_eq h
    have hfin : t.Finite := Set.finite_of_encard_eq_coe htc
    refine ⟨hfin.toFinset, ?_, fun m hm => (ppn_iff m).mp (hts (hfin.mem_toFinset.mp hm))⟩
    have := hfin.encard_eq_coe_toFinset_card
    rw [htc] at this
    exact_mod_cast this.le
  · rintro ⟨S, hS, hm⟩
    calc (11 : ℕ∞) ≤ (S.card : ℕ∞) := by exact_mod_cast hS
      _ = (↑S : Set ℕ).encard := (Set.encard_coe_eq_coe_finsetCard S).symm
      _ ≤ _ := Set.encard_le_encard fun m hmS => (ppn_iff m).mpr (hm m hmS)

theorem second_translation_holds : second_translation := equivalence.mp erdos_313_at_least_eleven_primary_pseudoperfect

end Erdos313ElevenPrimaryPseudoperfect

#print axioms Erdos313ElevenPrimaryPseudoperfect.second_translation_holds
