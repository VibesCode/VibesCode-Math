module

public import Mathlib
public import FormalConjectures.ErdosProblems.«1148»

@[expose] public section

namespace S1148

/-- bits t*t for t < c -/
def sq : ℕ → ℕ
  | 0 => 0
  | c + 1 => sq c ||| (1 <<< (c * c))

def s2 (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => s2 m k ||| (m <<< (k * k))

def rr (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => rr m k ||| (m >>> (k * k))

def maskOf : List ℕ → ℕ
  | [] => 0
  | x :: l => maskOf l ||| (1 <<< x)

lemma tb_one_shl (x i : ℕ) : (1 <<< x).testBit i = true ↔ i = x := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; simp [eq_comm]

lemma tb_sq (c i : ℕ) : (sq c).testBit i = true ↔ ∃ t < c, t * t = i := by
  induction c with
  | zero => simp [sq, Nat.zero_testBit]
  | succ c ih =>
    simp only [sq, Nat.testBit_lor, Bool.or_eq_true, ih, tb_one_shl]
    constructor
    · rintro (⟨t, ht, h⟩ | h)
      · exact ⟨t, by omega, h⟩
      · exact ⟨c, by omega, h.symm⟩
    · rintro ⟨t, ht, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · exact Or.inl ⟨t, ht, h⟩
      · exact Or.inr h.symm

lemma tb_s2 (m k i : ℕ) : (s2 m k).testBit i = true ↔ ∃ t < k, t * t ≤ i ∧ m.testBit (i - t * t) = true := by
  induction k with
  | zero => simp [s2, Nat.zero_testBit]
  | succ k ih =>
    simp only [s2, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro (⟨t, ht, h⟩ | h)
      · exact ⟨t, by omega, h⟩
      · exact ⟨k, by omega, h⟩
    · rintro ⟨t, ht, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · exact Or.inl ⟨t, ht, h⟩
      · exact Or.inr h

lemma tb_rr (m k i : ℕ) : (rr m k).testBit i = true ↔ ∃ t < k, m.testBit (i + t * t) = true := by
  induction k with
  | zero => simp [rr, Nat.zero_testBit]
  | succ k ih =>
    simp only [rr, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_shiftRight]
    constructor
    · rintro (⟨t, ht, h⟩ | h)
      · exact ⟨t, by omega, h⟩
      · exact ⟨k, by omega, by rw [Nat.add_comm]; exact h⟩
    · rintro ⟨t, ht, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · exact Or.inl ⟨t, ht, h⟩
      · exact Or.inr (by rw [Nat.add_comm]; exact h)

lemma tb_S2 (c i : ℕ) : (s2 (sq c) c).testBit i = true ↔ ∃ x < c, ∃ y < c, x * x + y * y = i := by
  rw [tb_s2]
  constructor
  · rintro ⟨t, ht, hle, h⟩
    rw [tb_sq] at h
    obtain ⟨u, hu, e⟩ := h
    exact ⟨u, hu, t, ht, by omega⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨y, hy, by omega, by rw [tb_sq]; exact ⟨x, hx, by omega⟩⟩

lemma tb_R (c i : ℕ) : (rr (s2 (sq c) c) c).testBit i = true ↔
    ∃ x < c, ∃ y < c, ∃ z < c, x * x + y * y = i + z * z := by
  rw [tb_rr]
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨x, hx, y, hy, e⟩ := (tb_S2 c _).mp h
    exact ⟨x, hx, y, hy, z, hz, e⟩
  · rintro ⟨x, hx, y, hy, z, hz, e⟩
    exact ⟨z, hz, (tb_S2 c _).mpr ⟨x, hx, y, hy, e⟩⟩

lemma tb_maskOf (l : List ℕ) (i : ℕ) : (maskOf l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [maskOf, Nat.zero_testBit]
  | cons x l ih =>
    simp only [maskOf, Nat.testBit_lor, Bool.or_eq_true, ih, tb_one_shl, List.mem_cons]
    tauto

/-- block check: every n in [lo, lo + w) is in E or representable with x, y, z < c -/
def blk (Em lo w c : ℕ) : Bool :=
  decide ((c - 1) * (c - 1) ≤ lo) &&
    ((((rr (s2 (sq c) c) c) ||| Em) >>> lo) &&& (2 ^ w - 1) == 2 ^ w - 1)

lemma blk_spec {E : List ℕ} {lo w c : ℕ} (h : blk (maskOf E) lo w c = true) :
    ∀ n, lo ≤ n → n < lo + w → n ∈ E ∨ Erdos1148.Erdos1148Prop n := by
  intro n h1 h2
  simp only [blk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hc, hm⟩ := h
  have hb : ((((rr (s2 (sq c) c) c) ||| maskOf E) >>> lo) &&& (2 ^ w - 1)).testBit (n - lo) = true := by
    rw [hm, Nat.testBit_two_pow_sub_one]; simp; omega
  rw [Nat.testBit_land, Nat.testBit_shiftRight, Nat.testBit_lor, Bool.and_eq_true, Bool.or_eq_true,
    show lo + (n - lo) = n by omega, tb_R, tb_maskOf] at hb
  rcases hb.1 with ⟨x, hx, y, hy, z, hz, e⟩ | hE
  · right
    have hsq : ∀ t < c, t ^ 2 ≤ n := fun t ht => by
      have : t * t ≤ (c - 1) * (c - 1) := Nat.mul_le_mul (by omega) (by omega)
      rw [pow_two]; omega
    exact ⟨x, y, z, by rw [pow_two, pow_two, pow_two]; omega, hsq x hx, hsq y hy, hsq z hz⟩
  · exact Or.inl hE

/-- non-representability of e with all squares below c*c -/
def nrep (e c : ℕ) : Bool :=
  decide (e < c * c) && decide (0 < e) && (((s2 (sq c) c) >>> e) &&& sq c == 0)

lemma nrep_spec {e c : ℕ} (h : nrep e c = true) : ¬ Erdos1148.Erdos1148Prop e := by
  rintro ⟨x, y, z, he, hx, hy, hz⟩
  simp only [nrep, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hc, hpos⟩, hm⟩ := h
  have lt : ∀ t, t ^ 2 ≤ e → t < c := fun t ht => by
    by_contra hh; push Not at hh
    have : c * c ≤ t * t := Nat.mul_le_mul hh hh
    rw [pow_two] at ht; omega
  have hb : (((s2 (sq c) c) >>> e) &&& sq c).testBit (z * z) = true := by
    rw [Nat.testBit_land, Nat.testBit_shiftRight, Bool.and_eq_true, tb_S2, tb_sq]
    refine ⟨⟨x, lt x hx, y, lt y hy, ?_⟩, z, lt z hz, rfl⟩
    rw [pow_two, pow_two, pow_two] at he; omega
  rw [hm, Nat.zero_testBit] at hb
  exact Bool.false_ne_true hb


def E : List ℕ := [3, 6, 11, 15, 22, 27, 35, 38, 42, 55, 59, 66, 78, 83, 87, 95, 110, 118, 123, 131, 143, 150, 187, 210, 222, 227, 255, 262, 266, 278, 299, 303, 323, 326, 395, 402, 447, 483, 502, 551, 563, 590, 618, 635, 678, 735, 755, 838, 843, 867, 902, 930, 942, 1003, 1007, 1034, 1091, 1162, 1190, 1295, 1326, 1482, 1523, 1770, 1790, 2067, 2103, 2407, 2483, 2598, 2782, 3422, 3495, 4686, 5447, 5727, 6563]

def B : List (ℕ × ℕ × ℕ) := [(0, 1, 1), (1, 3, 2), (4, 5, 3), (9, 7, 4), (16, 10, 5), (26, 10, 6), (36, 17, 7), (53, 14, 8), (67, 19, 9), (86, 21, 10), (107, 15, 11), (122, 25, 12), (147, 26, 13), (173, 30, 14), (203, 27, 15), (230, 37, 16), (267, 26, 17), (293, 34, 18), (327, 35, 19), (362, 45, 20), (407, 46, 21), (453, 54, 22), (507, 31, 23), (538, 53, 24), (591, 47, 25), (638, 45, 26), (683, 79, 27), (762, 53, 28), (815, 93, 29), (908, 70, 31), (978, 132, 32), (1110, 53, 34), (1163, 75, 35), (1238, 144, 36), (1382, 81, 38), (1463, 79, 39), (1542, 81, 40), (1623, 139, 41), (1762, 26, 42), (1788, 122, 43), (1910, 105, 44), (2015, 70, 45), (2085, 122, 46), (2207, 15, 47), (2222, 133, 48), (2355, 185, 49), (2540, 118, 51), (2658, 65, 52), (2723, 275, 53), (2998, 312, 55), (3310, 410, 58), (3720, 282, 61), (4002, 712, 64), (4714, 429, 69), (5143, 124, 72), (5267, 195, 73), (5462, 240, 74), (5702, 361, 76), (6063, 263, 78), (6326, 376, 80), (6702, 441, 82), (7143, 755, 85), (7898, 1041, 89), (8939, 1083, 95), (10022, 240, 101), (10262, 625, 102), (10887, 1496, 105), (12383, 2544, 112), (14927, 3255, 123), (18182, 2701, 135), (20883, 1955, 145), (22838, 6765, 152), (29603, 6180, 173), (35783, 6540, 190), (42323, 3240, 206), (45563, 6420, 214), (51983, 9804, 228), (61787, 9336, 249), (71123, 15360, 267), (86483, 21915, 295), (108398, 38040, 330), (146438, 54444, 383), (200882, 73860, 449), (274742, 102480, 525), (377222, 134736, 615), (511958, 241269, 716), (753227, 246774, 868)]

theorem b0 : blk (maskOf E) 0 1 1 = true := by decide +kernel

theorem b1 : blk (maskOf E) 1 3 2 = true := by decide +kernel

theorem b2 : blk (maskOf E) 4 5 3 = true := by decide +kernel

theorem b3 : blk (maskOf E) 9 7 4 = true := by decide +kernel

theorem b4 : blk (maskOf E) 16 10 5 = true := by decide +kernel

theorem b5 : blk (maskOf E) 26 10 6 = true := by decide +kernel

theorem b6 : blk (maskOf E) 36 17 7 = true := by decide +kernel

theorem b7 : blk (maskOf E) 53 14 8 = true := by decide +kernel

theorem b8 : blk (maskOf E) 67 19 9 = true := by decide +kernel

theorem b9 : blk (maskOf E) 86 21 10 = true := by decide +kernel

theorem b10 : blk (maskOf E) 107 15 11 = true := by decide +kernel

theorem b11 : blk (maskOf E) 122 25 12 = true := by decide +kernel

theorem b12 : blk (maskOf E) 147 26 13 = true := by decide +kernel

theorem b13 : blk (maskOf E) 173 30 14 = true := by decide +kernel

theorem b14 : blk (maskOf E) 203 27 15 = true := by decide +kernel

theorem b15 : blk (maskOf E) 230 37 16 = true := by decide +kernel

theorem b16 : blk (maskOf E) 267 26 17 = true := by decide +kernel

theorem b17 : blk (maskOf E) 293 34 18 = true := by decide +kernel

theorem b18 : blk (maskOf E) 327 35 19 = true := by decide +kernel

theorem b19 : blk (maskOf E) 362 45 20 = true := by decide +kernel

theorem b20 : blk (maskOf E) 407 46 21 = true := by decide +kernel

theorem b21 : blk (maskOf E) 453 54 22 = true := by decide +kernel

theorem b22 : blk (maskOf E) 507 31 23 = true := by decide +kernel

theorem b23 : blk (maskOf E) 538 53 24 = true := by decide +kernel

theorem b24 : blk (maskOf E) 591 47 25 = true := by decide +kernel

theorem b25 : blk (maskOf E) 638 45 26 = true := by decide +kernel

theorem b26 : blk (maskOf E) 683 79 27 = true := by decide +kernel

theorem b27 : blk (maskOf E) 762 53 28 = true := by decide +kernel

theorem b28 : blk (maskOf E) 815 93 29 = true := by decide +kernel

theorem b29 : blk (maskOf E) 908 70 31 = true := by decide +kernel

theorem b30 : blk (maskOf E) 978 132 32 = true := by decide +kernel

theorem b31 : blk (maskOf E) 1110 53 34 = true := by decide +kernel

theorem b32 : blk (maskOf E) 1163 75 35 = true := by decide +kernel

theorem b33 : blk (maskOf E) 1238 144 36 = true := by decide +kernel

theorem b34 : blk (maskOf E) 1382 81 38 = true := by decide +kernel

theorem b35 : blk (maskOf E) 1463 79 39 = true := by decide +kernel

theorem b36 : blk (maskOf E) 1542 81 40 = true := by decide +kernel

theorem b37 : blk (maskOf E) 1623 139 41 = true := by decide +kernel

theorem b38 : blk (maskOf E) 1762 26 42 = true := by decide +kernel

theorem b39 : blk (maskOf E) 1788 122 43 = true := by decide +kernel

theorem b40 : blk (maskOf E) 1910 105 44 = true := by decide +kernel

theorem b41 : blk (maskOf E) 2015 70 45 = true := by decide +kernel

theorem b42 : blk (maskOf E) 2085 122 46 = true := by decide +kernel

theorem b43 : blk (maskOf E) 2207 15 47 = true := by decide +kernel

theorem b44 : blk (maskOf E) 2222 133 48 = true := by decide +kernel

theorem b45 : blk (maskOf E) 2355 185 49 = true := by decide +kernel

theorem b46 : blk (maskOf E) 2540 118 51 = true := by decide +kernel

theorem b47 : blk (maskOf E) 2658 65 52 = true := by decide +kernel

theorem b48 : blk (maskOf E) 2723 275 53 = true := by decide +kernel

theorem b49 : blk (maskOf E) 2998 312 55 = true := by decide +kernel

theorem b50 : blk (maskOf E) 3310 410 58 = true := by decide +kernel

theorem b51 : blk (maskOf E) 3720 282 61 = true := by decide +kernel

theorem b52 : blk (maskOf E) 4002 712 64 = true := by decide +kernel

theorem b53 : blk (maskOf E) 4714 429 69 = true := by decide +kernel

theorem b54 : blk (maskOf E) 5143 124 72 = true := by decide +kernel

theorem b55 : blk (maskOf E) 5267 195 73 = true := by decide +kernel

theorem b56 : blk (maskOf E) 5462 240 74 = true := by decide +kernel

theorem b57 : blk (maskOf E) 5702 361 76 = true := by decide +kernel

theorem b58 : blk (maskOf E) 6063 263 78 = true := by decide +kernel

theorem b59 : blk (maskOf E) 6326 376 80 = true := by decide +kernel

theorem b60 : blk (maskOf E) 6702 441 82 = true := by decide +kernel

theorem b61 : blk (maskOf E) 7143 755 85 = true := by decide +kernel

theorem b62 : blk (maskOf E) 7898 1041 89 = true := by decide +kernel

theorem b63 : blk (maskOf E) 8939 1083 95 = true := by decide +kernel

theorem b64 : blk (maskOf E) 10022 240 101 = true := by decide +kernel

theorem b65 : blk (maskOf E) 10262 625 102 = true := by decide +kernel

theorem b66 : blk (maskOf E) 10887 1496 105 = true := by decide +kernel

theorem b67 : blk (maskOf E) 12383 2544 112 = true := by decide +kernel

theorem b68 : blk (maskOf E) 14927 3255 123 = true := by decide +kernel

theorem b69 : blk (maskOf E) 18182 2701 135 = true := by decide +kernel

theorem b70 : blk (maskOf E) 20883 1955 145 = true := by decide +kernel

theorem b71 : blk (maskOf E) 22838 6765 152 = true := by decide +kernel

theorem b72 : blk (maskOf E) 29603 6180 173 = true := by decide +kernel

theorem b73 : blk (maskOf E) 35783 6540 190 = true := by decide +kernel

theorem b74 : blk (maskOf E) 42323 3240 206 = true := by decide +kernel

theorem b75 : blk (maskOf E) 45563 6420 214 = true := by decide +kernel

theorem b76 : blk (maskOf E) 51983 9804 228 = true := by decide +kernel

theorem b77 : blk (maskOf E) 61787 9336 249 = true := by decide +kernel

theorem b78 : blk (maskOf E) 71123 15360 267 = true := by decide +kernel

theorem b79 : blk (maskOf E) 86483 21915 295 = true := by decide +kernel

theorem b80 : blk (maskOf E) 108398 38040 330 = true := by decide +kernel

theorem b81 : blk (maskOf E) 146438 54444 383 = true := by decide +kernel

theorem b82 : blk (maskOf E) 200882 73860 449 = true := by decide +kernel

theorem b83 : blk (maskOf E) 274742 102480 525 = true := by decide +kernel

theorem b84 : blk (maskOf E) 377222 134736 615 = true := by decide +kernel

theorem b85 : blk (maskOf E) 511958 241269 716 = true := by decide +kernel

theorem b86 : blk (maskOf E) 753227 246774 868 = true := by decide +kernel

def chain : List (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], s, X => decide (X < s)
  | (lo, w, _) :: l, s, X => decide (lo = s) && chain l (lo + w) X

lemma chain_spec : ∀ (l : List (ℕ × ℕ × ℕ)) (s X : ℕ), chain l s X = true →
    (∀ b ∈ l, blk (maskOf E) b.1 b.2.1 b.2.2 = true) →
    ∀ n, s ≤ n → n ≤ X → n ∈ E ∨ Erdos1148.Erdos1148Prop n := by
  intro l
  induction l with
  | nil => intro s X h _ n h1 h2; simp [chain] at h; omega
  | cons b l ih =>
    obtain ⟨lo, w, c⟩ := b
    intro s X h hb n h1 h2
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    by_cases hn : n < lo + w
    · exact blk_spec (hb _ (List.mem_cons_self ..)) n h1 hn
    · exact ih _ X h (fun b hb' => hb b (List.mem_cons_of_mem _ hb')) n (by omega) h2

theorem chain_ok : chain B 0 1000000 = true := by decide +kernel

theorem all_blk : ∀ b ∈ B, blk (maskOf E) b.1 b.2.1 b.2.2 = true := by
  simp only [B, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63, b64, b65, b66, b67, b68, b69, b70, b71, b72, b73, b74, b75, b76, b77, b78, b79, b80, b81, b82, b83, b84, b85, b86⟩

theorem n3 : ¬ Erdos1148.Erdos1148Prop 3 := nrep_spec (e := 3) (c := 2) (by decide +kernel)

theorem n6 : ¬ Erdos1148.Erdos1148Prop 6 := nrep_spec (e := 6) (c := 3) (by decide +kernel)

theorem n11 : ¬ Erdos1148.Erdos1148Prop 11 := nrep_spec (e := 11) (c := 4) (by decide +kernel)

theorem n15 : ¬ Erdos1148.Erdos1148Prop 15 := nrep_spec (e := 15) (c := 4) (by decide +kernel)

theorem n22 : ¬ Erdos1148.Erdos1148Prop 22 := nrep_spec (e := 22) (c := 5) (by decide +kernel)

theorem n27 : ¬ Erdos1148.Erdos1148Prop 27 := nrep_spec (e := 27) (c := 6) (by decide +kernel)

theorem n35 : ¬ Erdos1148.Erdos1148Prop 35 := nrep_spec (e := 35) (c := 6) (by decide +kernel)

theorem n38 : ¬ Erdos1148.Erdos1148Prop 38 := nrep_spec (e := 38) (c := 7) (by decide +kernel)

theorem n42 : ¬ Erdos1148.Erdos1148Prop 42 := nrep_spec (e := 42) (c := 7) (by decide +kernel)

theorem n55 : ¬ Erdos1148.Erdos1148Prop 55 := nrep_spec (e := 55) (c := 8) (by decide +kernel)

theorem n59 : ¬ Erdos1148.Erdos1148Prop 59 := nrep_spec (e := 59) (c := 8) (by decide +kernel)

theorem n66 : ¬ Erdos1148.Erdos1148Prop 66 := nrep_spec (e := 66) (c := 9) (by decide +kernel)

theorem n78 : ¬ Erdos1148.Erdos1148Prop 78 := nrep_spec (e := 78) (c := 9) (by decide +kernel)

theorem n83 : ¬ Erdos1148.Erdos1148Prop 83 := nrep_spec (e := 83) (c := 10) (by decide +kernel)

theorem n87 : ¬ Erdos1148.Erdos1148Prop 87 := nrep_spec (e := 87) (c := 10) (by decide +kernel)

theorem n95 : ¬ Erdos1148.Erdos1148Prop 95 := nrep_spec (e := 95) (c := 10) (by decide +kernel)

theorem n110 : ¬ Erdos1148.Erdos1148Prop 110 := nrep_spec (e := 110) (c := 11) (by decide +kernel)

theorem n118 : ¬ Erdos1148.Erdos1148Prop 118 := nrep_spec (e := 118) (c := 11) (by decide +kernel)

theorem n123 : ¬ Erdos1148.Erdos1148Prop 123 := nrep_spec (e := 123) (c := 12) (by decide +kernel)

theorem n131 : ¬ Erdos1148.Erdos1148Prop 131 := nrep_spec (e := 131) (c := 12) (by decide +kernel)

theorem n143 : ¬ Erdos1148.Erdos1148Prop 143 := nrep_spec (e := 143) (c := 12) (by decide +kernel)

theorem n150 : ¬ Erdos1148.Erdos1148Prop 150 := nrep_spec (e := 150) (c := 13) (by decide +kernel)

theorem n187 : ¬ Erdos1148.Erdos1148Prop 187 := nrep_spec (e := 187) (c := 14) (by decide +kernel)

theorem n210 : ¬ Erdos1148.Erdos1148Prop 210 := nrep_spec (e := 210) (c := 15) (by decide +kernel)

theorem n222 : ¬ Erdos1148.Erdos1148Prop 222 := nrep_spec (e := 222) (c := 15) (by decide +kernel)

theorem n227 : ¬ Erdos1148.Erdos1148Prop 227 := nrep_spec (e := 227) (c := 16) (by decide +kernel)

theorem n255 : ¬ Erdos1148.Erdos1148Prop 255 := nrep_spec (e := 255) (c := 16) (by decide +kernel)

theorem n262 : ¬ Erdos1148.Erdos1148Prop 262 := nrep_spec (e := 262) (c := 17) (by decide +kernel)

theorem n266 : ¬ Erdos1148.Erdos1148Prop 266 := nrep_spec (e := 266) (c := 17) (by decide +kernel)

theorem n278 : ¬ Erdos1148.Erdos1148Prop 278 := nrep_spec (e := 278) (c := 17) (by decide +kernel)

theorem n299 : ¬ Erdos1148.Erdos1148Prop 299 := nrep_spec (e := 299) (c := 18) (by decide +kernel)

theorem n303 : ¬ Erdos1148.Erdos1148Prop 303 := nrep_spec (e := 303) (c := 18) (by decide +kernel)

theorem n323 : ¬ Erdos1148.Erdos1148Prop 323 := nrep_spec (e := 323) (c := 18) (by decide +kernel)

theorem n326 : ¬ Erdos1148.Erdos1148Prop 326 := nrep_spec (e := 326) (c := 19) (by decide +kernel)

theorem n395 : ¬ Erdos1148.Erdos1148Prop 395 := nrep_spec (e := 395) (c := 20) (by decide +kernel)

theorem n402 : ¬ Erdos1148.Erdos1148Prop 402 := nrep_spec (e := 402) (c := 21) (by decide +kernel)

theorem n447 : ¬ Erdos1148.Erdos1148Prop 447 := nrep_spec (e := 447) (c := 22) (by decide +kernel)

theorem n483 : ¬ Erdos1148.Erdos1148Prop 483 := nrep_spec (e := 483) (c := 22) (by decide +kernel)

theorem n502 : ¬ Erdos1148.Erdos1148Prop 502 := nrep_spec (e := 502) (c := 23) (by decide +kernel)

theorem n551 : ¬ Erdos1148.Erdos1148Prop 551 := nrep_spec (e := 551) (c := 24) (by decide +kernel)

theorem n563 : ¬ Erdos1148.Erdos1148Prop 563 := nrep_spec (e := 563) (c := 24) (by decide +kernel)

theorem n590 : ¬ Erdos1148.Erdos1148Prop 590 := nrep_spec (e := 590) (c := 25) (by decide +kernel)

theorem n618 : ¬ Erdos1148.Erdos1148Prop 618 := nrep_spec (e := 618) (c := 25) (by decide +kernel)

theorem n635 : ¬ Erdos1148.Erdos1148Prop 635 := nrep_spec (e := 635) (c := 26) (by decide +kernel)

theorem n678 : ¬ Erdos1148.Erdos1148Prop 678 := nrep_spec (e := 678) (c := 27) (by decide +kernel)

theorem n735 : ¬ Erdos1148.Erdos1148Prop 735 := nrep_spec (e := 735) (c := 28) (by decide +kernel)

theorem n755 : ¬ Erdos1148.Erdos1148Prop 755 := nrep_spec (e := 755) (c := 28) (by decide +kernel)

theorem n838 : ¬ Erdos1148.Erdos1148Prop 838 := nrep_spec (e := 838) (c := 29) (by decide +kernel)

theorem n843 : ¬ Erdos1148.Erdos1148Prop 843 := nrep_spec (e := 843) (c := 30) (by decide +kernel)

theorem n867 : ¬ Erdos1148.Erdos1148Prop 867 := nrep_spec (e := 867) (c := 30) (by decide +kernel)

theorem n902 : ¬ Erdos1148.Erdos1148Prop 902 := nrep_spec (e := 902) (c := 31) (by decide +kernel)

theorem n930 : ¬ Erdos1148.Erdos1148Prop 930 := nrep_spec (e := 930) (c := 31) (by decide +kernel)

theorem n942 : ¬ Erdos1148.Erdos1148Prop 942 := nrep_spec (e := 942) (c := 31) (by decide +kernel)

theorem n1003 : ¬ Erdos1148.Erdos1148Prop 1003 := nrep_spec (e := 1003) (c := 32) (by decide +kernel)

theorem n1007 : ¬ Erdos1148.Erdos1148Prop 1007 := nrep_spec (e := 1007) (c := 32) (by decide +kernel)

theorem n1034 : ¬ Erdos1148.Erdos1148Prop 1034 := nrep_spec (e := 1034) (c := 33) (by decide +kernel)

theorem n1091 : ¬ Erdos1148.Erdos1148Prop 1091 := nrep_spec (e := 1091) (c := 34) (by decide +kernel)

theorem n1162 : ¬ Erdos1148.Erdos1148Prop 1162 := nrep_spec (e := 1162) (c := 35) (by decide +kernel)

theorem n1190 : ¬ Erdos1148.Erdos1148Prop 1190 := nrep_spec (e := 1190) (c := 35) (by decide +kernel)

theorem n1295 : ¬ Erdos1148.Erdos1148Prop 1295 := nrep_spec (e := 1295) (c := 36) (by decide +kernel)

theorem n1326 : ¬ Erdos1148.Erdos1148Prop 1326 := nrep_spec (e := 1326) (c := 37) (by decide +kernel)

theorem n1482 : ¬ Erdos1148.Erdos1148Prop 1482 := nrep_spec (e := 1482) (c := 39) (by decide +kernel)

theorem n1523 : ¬ Erdos1148.Erdos1148Prop 1523 := nrep_spec (e := 1523) (c := 40) (by decide +kernel)

theorem n1770 : ¬ Erdos1148.Erdos1148Prop 1770 := nrep_spec (e := 1770) (c := 43) (by decide +kernel)

theorem n1790 : ¬ Erdos1148.Erdos1148Prop 1790 := nrep_spec (e := 1790) (c := 43) (by decide +kernel)

theorem n2067 : ¬ Erdos1148.Erdos1148Prop 2067 := nrep_spec (e := 2067) (c := 46) (by decide +kernel)

theorem n2103 : ¬ Erdos1148.Erdos1148Prop 2103 := nrep_spec (e := 2103) (c := 46) (by decide +kernel)

theorem n2407 : ¬ Erdos1148.Erdos1148Prop 2407 := nrep_spec (e := 2407) (c := 50) (by decide +kernel)

theorem n2483 : ¬ Erdos1148.Erdos1148Prop 2483 := nrep_spec (e := 2483) (c := 50) (by decide +kernel)

theorem n2598 : ¬ Erdos1148.Erdos1148Prop 2598 := nrep_spec (e := 2598) (c := 51) (by decide +kernel)

theorem n2782 : ¬ Erdos1148.Erdos1148Prop 2782 := nrep_spec (e := 2782) (c := 53) (by decide +kernel)

theorem n3422 : ¬ Erdos1148.Erdos1148Prop 3422 := nrep_spec (e := 3422) (c := 59) (by decide +kernel)

theorem n3495 : ¬ Erdos1148.Erdos1148Prop 3495 := nrep_spec (e := 3495) (c := 60) (by decide +kernel)

theorem n4686 : ¬ Erdos1148.Erdos1148Prop 4686 := nrep_spec (e := 4686) (c := 69) (by decide +kernel)

theorem n5447 : ¬ Erdos1148.Erdos1148Prop 5447 := nrep_spec (e := 5447) (c := 74) (by decide +kernel)

theorem n5727 : ¬ Erdos1148.Erdos1148Prop 5727 := nrep_spec (e := 5727) (c := 76) (by decide +kernel)

theorem n6563 : ¬ Erdos1148.Erdos1148Prop 6563 := nrep_spec (e := 6563) (c := 82) (by decide +kernel)

theorem exc_spec : ∀ e ∈ E, ¬ Erdos1148.Erdos1148Prop e := by
  simp only [E, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]
  exact ⟨n3, n6, n11, n15, n22, n27, n35, n38, n42, n55, n59, n66, n78, n83, n87, n95, n110, n118, n123, n131, n143, n150, n187, n210, n222, n227, n255, n262, n266, n278, n299, n303, n323, n326, n395, n402, n447, n483, n502, n551, n563, n590, n618, n635, n678, n735, n755, n838, n843, n867, n902, n930, n942, n1003, n1007, n1034, n1091, n1162, n1190, n1295, n1326, n1482, n1523, n1770, n1790, n2067, n2103, n2407, n2483, n2598, n2782, n3422, n3495, n4686, n5447, n5727, n6563⟩

theorem main_iff : ∀ n ≤ 1000000, (¬ Erdos1148.Erdos1148Prop n ↔ n ∈ E) := by
  intro n hn
  constructor
  · intro h
    rcases chain_spec B 0 1000000 chain_ok all_blk n (Nat.zero_le _) hn with h' | h'
    · exact h'
    · exact absurd h' h
  · exact exc_spec n

end S1148

theorem erdos_1148_exceptions_up_to_million :
    ∀ n : ℕ, n ≤ 1000000 → (¬ Erdos1148.Erdos1148Prop n ↔ n ∈ ([3, 6, 11, 15, 22, 27, 35, 38, 42, 55,
      59, 66, 78, 83, 87, 95, 110, 118, 123, 131, 143, 150, 187, 210, 222, 227, 255, 262, 266, 278,
      299, 303, 323, 326, 395, 402, 447, 483, 502, 551, 563, 590, 618, 635, 678, 735, 755, 838, 843,
      867, 902, 930, 942, 1003, 1007, 1034, 1091, 1162, 1190, 1295, 1326, 1482, 1523, 1770, 1790,
      2067, 2103, 2407, 2483, 2598, 2782, 3422, 3495, 4686, 5447, 5727, 6563] : List ℕ)) := fun n hn => S1148.main_iff n hn
