module

public import Mathlib

@[expose] public section

namespace W16

def m8 (x : ℕ) : ℕ := x * (x + 1) * (x + 2) * (x + 3) * (x + 4) * (x + 5) * (x + 6) * (x + 7)

def pm8 (p a : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | L + 1 => pm8 p a L * (m8 (a + 8 * L) % p) % p

def pm (p a : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | L + 1 => pm p a L * (a + L) % p

lemma prod8 (c : ℕ) : ∏ x ∈ Finset.Ico c (c + 8), x = m8 c := by
  rw [Finset.prod_Ico_eq_prod_range, show c + 8 - c = 8 by omega]
  simp [Finset.prod_range_succ, m8]

lemma prod_mod8 (p a : ℕ) : ∀ L, (∏ x ∈ Finset.Ico a (a + 8 * L), x) % p = pm8 p a L := by
  intro L
  induction L with
  | zero => simp [pm8]
  | succ L ih =>
    rw [show a + 8 * (L + 1) = (a + 8 * L) + 8 by ring,
      ← Finset.prod_Ico_consecutive _ (by omega : a ≤ a + 8 * L) (by omega : a + 8 * L ≤ a + 8 * L + 8),
      prod8, pm8, Nat.mul_mod, ih]

lemma prod_mod (p a : ℕ) : ∀ L, (∏ x ∈ Finset.Ico a (a + L), x) % p = pm p a L := by
  intro L
  induction L with
  | zero => simp [pm]
  | succ L ih =>
    rw [← add_assoc, Finset.prod_Ico_succ_top (by omega), pm, Nat.mul_mod, ih, Nat.mul_mod_mod]

lemma piece_eq (p x L r y : ℕ) (h : x + 8 * L + r = y) :
    (∏ t ∈ Finset.Ico x y, t) % p = pm8 p x L * pm p (x + 8 * L) r % p := by
  subst h
  rw [← Finset.prod_Ico_consecutive _ (by omega : x ≤ x + 8 * L) (by omega : x + 8 * L ≤ x + 8 * L + r),
    Nat.mul_mod, prod_mod8, prod_mod]

lemma split (p a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    (∏ x ∈ Finset.Ico a c, x) % p = ((∏ x ∈ Finset.Ico a b, x) % p * ((∏ x ∈ Finset.Ico b c, x) % p)) % p := by
  rw [← Finset.prod_Ico_consecutive _ hab hbc, Nat.mul_mod]

end W16
