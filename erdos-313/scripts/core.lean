namespace S313

/-- a^e % m by binary powering, fuel f -/
def pm (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e => cond (Nat.beq (e % 2) 0) (pm a m f (e / 2) * pm a m f (e / 2) % m)
      (pm a m f (e / 2) * pm a m f (e / 2) % m * a % m)

lemma pm_spec (a m : ℕ) : ∀ f e, e < 2 ^ f → pm a m f e = a ^ e % m := by
  intro f
  induction f with
  | zero => intro e he; simp at he; subst he; simp [pm]
  | succ f ih =>
    intro e he
    have h2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    rw [pm, ih _ h2]
    have hsplit : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · have hb : Nat.beq (e % 2) 0 = true := by rw [h]; rfl
      rw [hb, cond_true, ← Nat.mul_mod, ← pow_add]
      congr 1; congr 1; omega
    · have hb : Nat.beq (e % 2) 0 = false := by rw [h]; rfl
      rw [hb, cond_false, ← Nat.mul_mod, Nat.mul_mod _ a, Nat.mod_mod, ← Nat.mul_mod, ← pow_add, ← pow_succ]
      congr 1; congr 1; omega

/-- divide out q from n as often as possible (fuel f) -/
def strip1 (q : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | f + 1, n => cond (Nat.beq (n % q) 0) (strip1 q f (n / q)) n

def strip (n : ℕ) : List ℕ → ℕ
  | [] => n
  | q :: l => strip (strip1 q 128 n) l

lemma strip1_dvd {q r : ℕ} (hr : r.Prime) (hq : q.Prime) (hne : r ≠ q) :
    ∀ f n, r ∣ n → r ∣ strip1 q f n := by
  intro f
  induction f with
  | zero => intro n h; exact h
  | succ f ih =>
    intro n h
    rw [strip1]
    cases hb : Nat.beq (n % q) 0
    · exact h
    · simp only [cond_true]
      apply ih
      have hqn : q ∣ n := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)
      obtain ⟨m, rfl⟩ := hqn
      rw [Nat.mul_div_cancel_left _ hq.pos]
      rcases (Nat.Prime.dvd_mul hr).mp h with h1 | h1
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hq).mp h1) hne
      · exact h1

lemma strip_mem {r : ℕ} (hr : r.Prime) : ∀ (l : List ℕ) n, (∀ q ∈ l, q.Prime) → r ∣ n →
    strip n l = 1 → r ∈ l := by
  intro l
  induction l with
  | nil => intro n _ h h1; simp only [strip] at h1; subst h1; exact absurd (Nat.eq_one_of_dvd_one h) hr.one_lt.ne'
  | cons q l ih =>
    intro n hl h h1
    by_cases hrq : r = q
    · exact hrq ▸ List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        (strip1_dvd hr (hl q (List.mem_cons_self ..)) hrq 128 n h) h1)

def luc (p a : ℕ) (Q : List ℕ) : Bool :=
  Nat.ble 2 p && Nat.blt p (2 ^ 128) && Nat.beq (pm a p 128 (p - 1)) 1 &&
    Q.all (fun q => !Nat.beq (pm a p 128 ((p - 1) / q)) 1) && Nat.beq (strip (p - 1) Q) 1

theorem luc_spec {p a : ℕ} {Q : List ℕ} (h : luc p a Q = true) (hQ : ∀ q ∈ Q, q.Prime) : p.Prime := by
  simp only [luc, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have key : ∀ e, ((a : ZMod p) ^ e = 1 ↔ a ^ e % p = 1) := by
    intro e
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.one_mod_eq_one.mpr (by omega)]
  have hpm : ∀ e, e ≤ p - 1 → pm a p 128 e = a ^ e % p := fun e he => pm_spec a p 128 e (by omega)
  refine lucas_primality p (a : ZMod p) ((key _).mpr (by rw [← hpm _ le_rfl]; exact h3)) ?_
  intro q hq hdvd
  have hmem : q ∈ Q := strip_mem hq Q (p - 1) hQ hdvd h5
  have h4q := h4 q hmem
  intro he
  rw [key, ← hpm _ (Nat.div_le_self _ _)] at he
  rw [he] at h4q
  exact absurd h4q (by decide)

end S313
