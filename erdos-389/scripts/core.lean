namespace S389
open Finset Nat

/-- Legendre: sum of m / p^j, stopping at 0 -/
def leg (p : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | m, f + 1 => cond (Nat.beq m 0) 0 (m / p + leg p (m / p) f)

lemma leg_spec (p : ℕ) [hp : Fact p.Prime] : ∀ f m, m < p ^ f → leg p m f = padicValNat p m ! := by
  intro f
  induction f with
  | zero => intro m hm; simp at hm; subst hm; simp [leg]
  | succ f ih =>
    intro m hm
    by_cases h0 : m = 0
    · subst h0; simp [leg]
    have hb : Nat.beq m 0 = false := by rw [Bool.eq_false_iff]; intro h; exact h0 (Nat.eq_of_beq_eq_true h)
    rw [leg, hb, cond_false]
    have hp1 := hp.out.one_lt
    have hmp : m / p < p ^ f := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [pow_succ] at hm; exact hm
    rw [ih _ hmp]
    conv_rhs => rw [← Nat.div_add_mod m p]
    rw [padicValNat_factorial_mul_add _ (Nat.mod_lt _ (by omega)), padicValNat_factorial_mul]
    ring

lemma prodL (n k : ℕ) (hn : 1 ≤ n) : (n - 1)! * ∏ i ∈ range k, (n + i) = (n + k - 1)! := by
  rw [← Nat.ascFactorial_eq_prod_range, Nat.factorial_mul_ascFactorial' n k hn]

lemma prodU (n k : ℕ) (hn : 1 ≤ n) : (n + k - 1)! * ∏ i ∈ range k, (n + k + i) = (n + 2 * k - 1)! := by
  rw [← Nat.ascFactorial_eq_prod_range, Nat.factorial_mul_ascFactorial' (n + k) k (by omega)]
  congr 1; omega

def fails (n k p : ℕ) : Bool :=
  Nat.blt (leg p (n + 2 * k - 1) 17 + leg p (n - 1) 17) (2 * leg p (n + k - 1) 17)

lemma fails_spec {n k p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hb : n + 2 * k - 1 < 2 ^ 17)
    (h : fails n k p = true) : ¬ (∏ i ∈ range k, (n + i) ∣ ∏ i ∈ range k, (n + k + i)) := by
  have := Fact.mk hp
  intro hd
  have hpow : ∀ m, m ≤ n + 2 * k - 1 → m < p ^ 17 := fun m hm =>
    lt_of_lt_of_le (by omega) (Nat.pow_le_pow_left hp.two_le 17)
  simp only [fails, Nat.blt_eq] at h
  rw [leg_spec p 17 _ (hpow _ le_rfl), leg_spec p 17 _ (hpow _ (by omega)),
    leg_spec p 17 _ (hpow _ (by omega))] at h
  have hL0 : ∏ i ∈ range k, (n + i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by omega
  have hU0 : ∏ i ∈ range k, (n + k + i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by omega
  have e1 := congrArg (padicValNat p) (prodL n k hn)
  have e2 := congrArg (padicValNat p) (prodU n k hn)
  rw [padicValNat.mul (Nat.factorial_ne_zero _) hL0] at e1
  rw [padicValNat.mul (Nat.factorial_ne_zero _) hU0] at e2
  have hle : padicValNat p (∏ i ∈ range k, (n + i)) ≤ padicValNat p (∏ i ∈ range k, (n + k + i)) :=
    (padicValNat_dvd_iff_le hU0).mp (dvd_trans pow_padicValNat_dvd hd)
  omega

/-- trial division, valid for p < 213 * 213 -/
def isPr (p : ℕ) : Bool :=
  Nat.ble 2 p && Nat.blt p 45369 &&
    (List.range 213).all (fun d => Nat.blt d 2 || Nat.blt p (d * d) || Nat.blt 0 (p % d))

lemma isPr_spec {p : ℕ} (h : isPr p = true) : p.Prime := by
  simp only [isPr, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h1, fun m hm hms hdvd => ?_⟩
  have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
  have hm213 : m < 213 := by
    by_contra hh; push Not at hh
    have : 213 * 213 ≤ m * m := Nat.mul_le_mul hh hh
    omega
  rcases h3 m hm213 with (h | h) | h
  · omega
  · omega
  · rw [Nat.mod_eq_zero_of_dvd hdvd] at h; omega

def maskOf : List ℕ → ℕ
  | [] => 0
  | x :: l => maskOf l ||| (1 <<< x)

lemma tb_maskOf (l : List ℕ) (i : ℕ) : (maskOf l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [maskOf, Nat.zero_testBit]
  | cons x l ih =>
    simp only [maskOf, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.one_shiftLeft, Nat.testBit_two_pow,
      decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h.symm
    · rintro (h | h)
      · exact Or.inr h.symm
      · exact Or.inl h

def chk (n M : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | k, C, c + 1 => (M.testBit (C % 65536) && fails n k (C % 65536)) && chk n M (k + 1) (C / 65536) c

lemma chk_spec {n M : ℕ} (hn : 1 ≤ n) (hM : ∀ p, M.testBit p = true → p.Prime) :
    ∀ c k C, chk n M k C c = true → ∀ j, k ≤ j → j < k + c → n + 2 * j - 1 < 2 ^ 17 →
      ¬ (∏ i ∈ range j, (n + i) ∣ ∏ i ∈ range j, (n + j + i)) := by
  intro c
  induction c with
  | zero => intro k C _ j h1 h2; omega
  | succ c ih =>
    intro k C h j h1 h2 hb
    simp only [chk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact fails_spec hn (hM _ h.1.1) hb h.1.2
    · exact ih _ _ h.2 j h1 (by omega) hb

/-- product of a, a+1, ..., a + 2^d - 1 -/
def pt (a : ℕ) : ℕ → ℕ
  | 0 => a
  | d + 1 => pt a d * pt (a + 2 ^ d) d

lemma pt_spec : ∀ d a, pt a d = ∏ i ∈ range (2 ^ d), (a + i) := by
  intro d
  induction d with
  | zero => intro a; simp [pt]
  | succ d ih =>
    intro a
    rw [pt, ih, ih, pow_succ, mul_two, Finset.prod_range_add]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by ring

/-- product of a, ..., a + k - 1 for k < 2^d -/
def pk : ℕ → ℕ → ℕ → ℕ
  | _, k, 0 => if k = 0 then 1 else 1
  | a, k, d + 1 => if 2 ^ d ≤ k then pt a d * pk (a + 2 ^ d) (k - 2 ^ d) d else pk a k d

lemma pk_spec : ∀ d a k, k < 2 ^ d → pk a k d = ∏ i ∈ range k, (a + i) := by
  intro d
  induction d with
  | zero => intro a k hk; simp at hk; subst hk; simp [pk]
  | succ d ih =>
    intro a k hk
    rw [pk]
    split_ifs with h
    · rw [pt_spec, ih _ _ (by rw [pow_succ] at hk; omega)]
      obtain ⟨r, rfl⟩ : ∃ r, k = 2 ^ d + r := ⟨k - 2 ^ d, by omega⟩
      rw [Nat.add_sub_cancel_left, Finset.prod_range_add]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by ring
    · exact ih _ _ (by omega)

lemma exist_spec {n k : ℕ} (hk : k < 2 ^ 17) (h : pk (n + k) k 17 % pk n k 17 = 0) :
    ∏ i ∈ range k, (n + i) ∣ ∏ i ∈ range k, (n + k + i) := by
  rw [← pk_spec 17 _ _ hk, ← pk_spec 17 _ _ hk]
  exact Nat.dvd_of_mod_eq_zero h

end S389
