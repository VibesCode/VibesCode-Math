module

public import Mathlib

@[expose] public section

namespace Rows4

def newton (X : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => let y := (x + X / x) / 2; if y < x then newton X f y else x

def isq (X : ℕ) : ℕ := if X < 2 then X else newton X 64 (2 ^ ((Nat.log2 X + 2) / 2))

def nonSq (Y : ℕ) : Bool := let r := isq Y; r * r < Y && Y < (r + 1) * (r + 1)

def checkPair (s n : ℕ) : Bool :=
  let V := n * n + 5 * n + 5
  if s ≤ V then true else
  let X := s * s * (V * V - 1) + 1
  let r := isq X
  if r * r = X then nonSq (4 * r + 5) else (r * r < X && X < (r + 1) * (r + 1))

def checkNs (s : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkPair s k && checkNs s k

def checkSs (a : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (a + k < 2 || checkNs (a + k) 48) && checkSs a k

lemma not_between {r t : ℕ} (h1 : r * r < t * t) (h2 : t * t < (r + 1) * (r + 1)) : False := by
  have a := Nat.mul_self_lt_mul_self_iff.mp h1
  have b := Nat.mul_self_lt_mul_self_iff.mp h2
  omega

lemma nonSq_spec {Y : ℕ} (h : nonSq Y = true) (t : ℕ) : t * t ≠ Y := by
  intro ht
  simp only [nonSq, Bool.and_eq_true, decide_eq_true_eq] at h
  exact not_between (ht ▸ h.1) (ht ▸ h.2)

lemma checkPair_spec {s n m : ℕ} (hc : checkPair s n = true) (hV : n * n + 5 * n + 5 < s)
    (hX : s * s * ((n * n + 5 * n + 5) * (n * n + 5 * n + 5) - 1) + 1
      = (m * m + 5 * m + 5) * (m * m + 5 * m + 5)) : False := by
  unfold checkPair at hc
  simp only [show ¬ s ≤ n * n + 5 * n + 5 by omega, if_false] at hc
  rw [hX] at hc
  set U := m * m + 5 * m + 5
  set r := isq (U * U)
  by_cases hr : r * r = U * U
  · rw [if_pos hr] at hc
    have hrU : r = U := Nat.mul_self_inj.mp hr
    rw [hrU] at hc
    exact nonSq_spec hc (2 * m + 5) (by simp only [U]; ring)
  · rw [if_neg hr] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact not_between hc.1 hc.2

/-- The fold over the integers gives `V < s`. -/
lemma V_lt {s U V : ℤ} (hs : 2 ≤ s) (hV : 5 ≤ V) (hU : 0 ≤ U)
    (h : s ^ 2 * (V ^ 2 - 1) = U ^ 2 - 1) : V < s := by
  have hsV : 0 < s * V := by positivity
  have hd : 0 < s * V - U := by
    by_contra hc
    push Not at hc
    have h2 : (s * V) ^ 2 ≤ U ^ 2 := by nlinarith
    nlinarith
  have hde : (s * V - U) * (s * V + U) = s ^ 2 - 1 := by linear_combination h
  have he : s * V + U ≤ s ^ 2 - 1 := by nlinarith
  nlinarith

lemma fold_four (t : ℕ) :
    ((t : ℤ) + 1) * (t + 2) * (t + 3) * (t + 4) = ((t : ℤ) ^ 2 + 5 * t + 5) ^ 2 - 1 := by
  ring

theorem chunk0 : checkSs 0 100 = true := by decide +kernel
theorem chunk100 : checkSs 100 100 = true := by decide +kernel
theorem chunk200 : checkSs 200 100 = true := by decide +kernel
theorem chunk300 : checkSs 300 100 = true := by decide +kernel
theorem chunk400 : checkSs 400 100 = true := by decide +kernel
theorem chunk500 : checkSs 500 100 = true := by decide +kernel
theorem chunk600 : checkSs 600 100 = true := by decide +kernel
theorem chunk700 : checkSs 700 100 = true := by decide +kernel
theorem chunk800 : checkSs 800 100 = true := by decide +kernel
theorem chunk900 : checkSs 900 100 = true := by decide +kernel
theorem chunk1000 : checkSs 1000 100 = true := by decide +kernel
theorem chunk1100 : checkSs 1100 100 = true := by decide +kernel
theorem chunk1200 : checkSs 1200 100 = true := by decide +kernel
theorem chunk1300 : checkSs 1300 100 = true := by decide +kernel
theorem chunk1400 : checkSs 1400 100 = true := by decide +kernel
theorem chunk1500 : checkSs 1500 100 = true := by decide +kernel
theorem chunk1600 : checkSs 1600 100 = true := by decide +kernel
theorem chunk1700 : checkSs 1700 100 = true := by decide +kernel
theorem chunk1800 : checkSs 1800 100 = true := by decide +kernel
theorem chunk1900 : checkSs 1900 100 = true := by decide +kernel
theorem chunk2000 : checkSs 2000 100 = true := by decide +kernel
theorem chunk2100 : checkSs 2100 100 = true := by decide +kernel
theorem chunk2200 : checkSs 2200 100 = true := by decide +kernel
theorem chunk2300 : checkSs 2300 78 = true := by decide +kernel

lemma checkNs_spec {s N : ℕ} (h : checkNs s N = true) : ∀ n < N, checkPair s n = true := by
  induction N with
  | zero => intro n hn; omega
  | succ k ih =>
    simp only [checkNs, Bool.and_eq_true] at h
    intro n hn
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h1 | h1
    · exact ih h.2 n h1
    · exact h1 ▸ h.1

lemma checkSs_spec {a L : ℕ} (h : checkSs a L = true) : ∀ k < L, a + k < 2 ∨ checkNs (a + k) 48 = true := by
  induction L with
  | zero => intro k hk; omega
  | succ j ih =>
    simp only [checkSs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h1 | h1
    · exact ih h.2 k h1
    · exact h1 ▸ h.1

lemma all_s (s : ℕ) (hs : 2 ≤ s) (hs2 : s < 2378) : checkNs s 48 = true := by
  have key : ∀ a L, checkSs a L = true → a ≤ s → s < a + L → checkNs s 48 = true := by
    intro a L h h1 h2
    rcases checkSs_spec h (s - a) (by omega) with h3 | h3
    · omega
    · rwa [show a + (s - a) = s by omega] at h3
  by_cases c0 : s < 100
  · exact key 0 100 chunk0 (by omega) c0
  by_cases c100 : s < 200
  · exact key 100 100 chunk100 (by omega) c100
  by_cases c200 : s < 300
  · exact key 200 100 chunk200 (by omega) c200
  by_cases c300 : s < 400
  · exact key 300 100 chunk300 (by omega) c300
  by_cases c400 : s < 500
  · exact key 400 100 chunk400 (by omega) c400
  by_cases c500 : s < 600
  · exact key 500 100 chunk500 (by omega) c500
  by_cases c600 : s < 700
  · exact key 600 100 chunk600 (by omega) c600
  by_cases c700 : s < 800
  · exact key 700 100 chunk700 (by omega) c700
  by_cases c800 : s < 900
  · exact key 800 100 chunk800 (by omega) c800
  by_cases c900 : s < 1000
  · exact key 900 100 chunk900 (by omega) c900
  by_cases c1000 : s < 1100
  · exact key 1000 100 chunk1000 (by omega) c1000
  by_cases c1100 : s < 1200
  · exact key 1100 100 chunk1100 (by omega) c1100
  by_cases c1200 : s < 1300
  · exact key 1200 100 chunk1200 (by omega) c1200
  by_cases c1300 : s < 1400
  · exact key 1300 100 chunk1300 (by omega) c1300
  by_cases c1400 : s < 1500
  · exact key 1400 100 chunk1400 (by omega) c1400
  by_cases c1500 : s < 1600
  · exact key 1500 100 chunk1500 (by omega) c1500
  by_cases c1600 : s < 1700
  · exact key 1600 100 chunk1600 (by omega) c1600
  by_cases c1700 : s < 1800
  · exact key 1700 100 chunk1700 (by omega) c1700
  by_cases c1800 : s < 1900
  · exact key 1800 100 chunk1800 (by omega) c1800
  by_cases c1900 : s < 2000
  · exact key 1900 100 chunk1900 (by omega) c1900
  by_cases c2000 : s < 2100
  · exact key 2000 100 chunk2000 (by omega) c2000
  by_cases c2100 : s < 2200
  · exact key 2100 100 chunk2100 (by omega) c2100
  by_cases c2200 : s < 2300
  · exact key 2200 100 chunk2200 (by omega) c2200
  by_cases c2300 : s < 2378
  · exact key 2300 78 chunk2300 (by omega) c2300
  omega

end Rows4

open Rows4

theorem erdos_686_rows_of_four_least_square :
    (∀ s : ℕ, 2 ≤ s → s < 2378 → ¬ ∃ᵉ (n : ℕ) (m ≥ n + 4),
      ((s ^ 2 : ℕ) : ℚ) = (∏ i ∈ Finset.Icc 1 4, (m + i)) / (∏ i ∈ Finset.Icc 1 4, (n + i))) ∧
    (∃ᵉ (n : ℕ) (m ≥ n + 4),
      ((2378 ^ 2 : ℕ) : ℚ) = (∏ i ∈ Finset.Icc 1 4, (m + i)) / (∏ i ∈ Finset.Icc 1 4, (n + i))) := by
  refine ⟨?_, ?_⟩
  · intro s hs hsB ⟨n, m, _hm, h⟩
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
    have hVs : ((n : ℤ) ^ 2 + 5 * n + 5) < s :=
      V_lt (U := (m : ℤ) ^ 2 + 5 * m + 5) (by exact_mod_cast hs)
        (by nlinarith [sq_nonneg (n : ℤ), (Nat.cast_nonneg n : (0 : ℤ) ≤ n)]) (by positivity) hz
    have hVs' : n * n + 5 * n + 5 < s := by
      have : ((n * n + 5 * n + 5 : ℕ) : ℤ) < s := by push_cast; nlinarith
      exact_mod_cast this
    have hn48 : n < 48 := by nlinarith
    have hX : s * s * ((n * n + 5 * n + 5) * (n * n + 5 * n + 5) - 1) + 1
        = (m * m + 5 * m + 5) * (m * m + 5 * m + 5) := by
      have h1 : 1 ≤ (n * n + 5 * n + 5) * (n * n + 5 * n + 5) := by nlinarith
      zify [h1]
      linear_combination hz
    exact checkPair_spec (checkNs_spec (all_s s hs hsB) n hn48) hVs' hX
  · refine ⟨32, 1679, by norm_num, ?_⟩
    norm_num [Finset.prod_Icc_succ_top, Finset.Icc_self, Finset.prod_singleton]
