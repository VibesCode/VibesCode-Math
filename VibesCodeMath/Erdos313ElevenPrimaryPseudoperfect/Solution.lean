module

public import Mathlib
public import FormalConjectures.ErdosProblems.«313»

@[expose] public section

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



theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr769 : Nat.Prime 769 := by norm_num
theorem pr1979 : Nat.Prime 1979 := by norm_num
theorem pr3109 : Nat.Prime 3109 := by norm_num
theorem pr5059 : Nat.Prime 5059 := by norm_num
theorem pr10093 : Nat.Prime 10093 := by norm_num
theorem pr15887 : Nat.Prime 15887 := by norm_num
theorem pr16879 : Nat.Prime 16879 := by norm_num
theorem pr17137 : Nat.Prime 17137 := by norm_num
theorem pr23911 : Nat.Prime 23911 := by norm_num
theorem pr27583 : Nat.Prime 27583 := by norm_num
theorem pr47059 : Nat.Prime 47059 := by norm_num
theorem pr183571 : Nat.Prime 183571 := by norm_num
theorem pr398323 : Nat.Prime 398323 := by norm_num
theorem pr499493 : Nat.Prime 499493 := by norm_num
theorem ok100788283 : luc 100788283 7 [2, 3, 7, 29, 27583] = true := by decide +kernel
theorem pr100788283 : Nat.Prime 100788283 := luc_spec ok100788283 (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]; exact ⟨pr2, pr3, pr7, pr29, pr27583⟩)
theorem ok834998657 : luc 834998657 3 [2, 17, 499, 769] = true := by decide +kernel
theorem pr834998657 : Nat.Prime 834998657 := luc_spec ok834998657 (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]; exact ⟨pr2, pr17, pr499, pr769⟩)
theorem ok2217342227 : luc 2217342227 2 [2, 11, 100788283] = true := by decide +kernel
theorem pr2217342227 : Nat.Prime 2217342227 := luc_spec ok2217342227 (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]; exact ⟨pr2, pr11, pr100788283⟩)
theorem ok78595501069 : luc 78595501069 2 [2, 3, 7, 29, 398323] = true := by decide +kernel
theorem pr78595501069 : Nat.Prime 78595501069 := luc_spec ok78595501069 (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]; exact ⟨pr2, pr3, pr7, pr29, pr398323⟩)
theorem ok746488799359 : luc 746488799359 7 [2, 3, 149, 834998657] = true := by decide +kernel
theorem pr746488799359 : Nat.Prime 746488799359 := luc_spec ok746488799359 (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]; exact ⟨pr2, pr3, pr149, pr834998657⟩)
theorem ok1729101023519 : luc 1729101023519 11 [2, 11, 78595501069] = true := by decide +kernel
theorem pr1729101023519 : Nat.Prime 1729101023519 := luc_spec ok1729101023519 (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]; exact ⟨pr2, pr11, pr78595501069⟩)
theorem ok43296350362823 : luc 43296350362823 5 [2, 29, 746488799359] = true := by decide +kernel
theorem pr43296350362823 : Nat.Prime 43296350362823 := luc_spec ok43296350362823 (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]; exact ⟨pr2, pr29, pr746488799359⟩)
theorem ok39636533431608593 : luc 39636533431608593 3 [2, 41, 5059, 23911, 499493] = true := by decide +kernel
theorem pr39636533431608593 : Nat.Prime 39636533431608593 := luc_spec ok39636533431608593 (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]; exact ⟨pr2, pr41, pr5059, pr23911, pr499493⟩)
theorem ok5998279018951962403 : luc 5998279018951962403 3 [2, 3, 11, 17, 101, 157, 1979, 10093, 16879] = true := by decide +kernel
theorem pr5998279018951962403 : Nat.Prime 5998279018951962403 := luc_spec ok5998279018951962403 (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]; exact ⟨pr2, pr3, pr11, pr17, pr101, pr157, pr1979, pr10093, pr16879⟩)
theorem ok16747228105523262714361 : luc 16747228105523262714361 34 [2, 3, 5, 7, 503, 39636533431608593] = true := by decide +kernel
theorem pr16747228105523262714361 : Nat.Prime 16747228105523262714361 := luc_spec ok16747228105523262714361 (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]; exact ⟨pr2, pr3, pr5, pr7, pr503, pr39636533431608593⟩)
theorem ok54276895434139407247582854229 : luc 54276895434139407247582854229 2 [2, 3, 17, 15887, 16747228105523262714361] = true := by decide +kernel
theorem pr54276895434139407247582854229 : Nat.Prime 54276895434139407247582854229 := luc_spec ok54276895434139407247582854229 (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]; exact ⟨pr2, pr3, pr17, pr15887, pr16747228105523262714361⟩)
theorem ppn2 : Erdos313.IsPrimaryPseudoperfect 2 :=
  ⟨{2}, by norm_num, ⟨2, by simp⟩, by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl
    · exact pr2,
    by norm_num [Finset.sum_insert]⟩
theorem ppn6 : Erdos313.IsPrimaryPseudoperfect 6 :=
  ⟨{2, 3}, by norm_num, ⟨2, by simp⟩, by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact pr2
    · exact pr3,
    by norm_num [Finset.sum_insert]⟩
theorem ppn42 : Erdos313.IsPrimaryPseudoperfect 42 :=
  ⟨{2, 3, 7}, by norm_num, ⟨2, by simp⟩, by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact pr2
    · exact pr3
    · exact pr7,
    by norm_num [Finset.sum_insert]⟩
theorem ppn1806 : Erdos313.IsPrimaryPseudoperfect 1806 :=
  ⟨{2, 3, 7, 43}, by norm_num, ⟨2, by simp⟩, by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr43,
    by norm_num [Finset.sum_insert]⟩
theorem ppn47058 : Erdos313.IsPrimaryPseudoperfect 47058 :=
  ⟨{2, 3, 11, 23, 31}, by norm_num, ⟨2, by simp⟩, by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr3
    · exact pr11
    · exact pr23
    · exact pr31,
    by norm_num [Finset.sum_insert]⟩
theorem ppn2214502422 : Erdos313.IsPrimaryPseudoperfect 2214502422 :=
  ⟨{2, 3, 11, 23, 31, 47059}, by norm_num, ⟨2, by simp⟩, by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr3
    · exact pr11
    · exact pr23
    · exact pr31
    · exact pr47059,
    by norm_num [Finset.sum_insert]⟩
theorem ppn52495396602 : Erdos313.IsPrimaryPseudoperfect 52495396602 :=
  ⟨{2, 3, 11, 17, 101, 149, 3109}, by norm_num, ⟨2, by simp⟩, by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr3
    · exact pr11
    · exact pr17
    · exact pr101
    · exact pr149
    · exact pr3109,
    by norm_num [Finset.sum_insert]⟩
theorem ppn5998279018951962402 : Erdos313.IsPrimaryPseudoperfect 5998279018951962402 :=
  ⟨{2, 3, 11, 17, 101, 157, 1979, 10093, 16879}, by norm_num, ⟨2, by simp⟩, by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr3
    · exact pr11
    · exact pr17
    · exact pr101
    · exact pr157
    · exact pr1979
    · exact pr10093
    · exact pr16879,
    by norm_num [Finset.sum_insert]⟩
theorem ppn8490421583559688410706771261086 : Erdos313.IsPrimaryPseudoperfect 8490421583559688410706771261086 :=
  ⟨{2, 3, 11, 23, 31, 47059, 2217342227, 1729101023519}, by norm_num, ⟨2, by simp⟩, by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr3
    · exact pr11
    · exact pr23
    · exact pr31
    · exact pr47059
    · exact pr2217342227
    · exact pr1729101023519,
    by norm_num [Finset.sum_insert]⟩
theorem ppn35979351189199316534587473905773572006 : Erdos313.IsPrimaryPseudoperfect 35979351189199316534587473905773572006 :=
  ⟨{2, 3, 11, 17, 101, 157, 1979, 10093, 16879, 5998279018951962403}, by norm_num, ⟨2, by simp⟩, by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr3
    · exact pr11
    · exact pr17
    · exact pr101
    · exact pr157
    · exact pr1979
    · exact pr10093
    · exact pr16879
    · exact pr5998279018951962403,
    by norm_num [Finset.sum_insert]⟩
theorem ppn2318487344461212044808266715505249967391337588451045543300838 : Erdos313.IsPrimaryPseudoperfect 2318487344461212044808266715505249967391337588451045543300838 :=
  ⟨{2, 3, 7, 61, 167, 733, 17137, 183571, 43296350362823, 54276895434139407247582854229}, by norm_num, ⟨2, by simp⟩, by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr61
    · exact pr167
    · exact pr733
    · exact pr17137
    · exact pr183571
    · exact pr43296350362823
    · exact pr54276895434139407247582854229,
    by norm_num [Finset.sum_insert]⟩
theorem main : 11 ≤ Set.encard {n | Erdos313.IsPrimaryPseudoperfect n} := by
  let S : Finset ℕ := {2, 6, 42, 1806, 47058, 2214502422, 52495396602, 5998279018951962402, 8490421583559688410706771261086, 35979351189199316534587473905773572006, 2318487344461212044808266715505249967391337588451045543300838}
  have hS : (↑S : Set ℕ) ⊆ {n | Erdos313.IsPrimaryPseudoperfect n} := by
    intro x hx
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ppn2
    · exact ppn6
    · exact ppn42
    · exact ppn1806
    · exact ppn47058
    · exact ppn2214502422
    · exact ppn52495396602
    · exact ppn5998279018951962402
    · exact ppn8490421583559688410706771261086
    · exact ppn35979351189199316534587473905773572006
    · exact ppn2318487344461212044808266715505249967391337588451045543300838
  calc (11 : ℕ∞)
      = ((S.card : ℕ) : ℕ∞) := by decide
    _ = (↑S : Set ℕ).encard := (Set.encard_coe_eq_coe_finsetCard S).symm
    _ ≤ Set.encard {n | Erdos313.IsPrimaryPseudoperfect n} := Set.encard_le_encard hS

end S313

theorem erdos_313_at_least_eleven_primary_pseudoperfect :
    11 ≤ Set.encard {n | Erdos313.IsPrimaryPseudoperfect n} := S313.main
