module

public import FormalConjectures.ErdosProblems.«340»

@[expose] public section

namespace S340
open Finset

lemma sidon_insert {A : Finset ℕ} (hA : IsSidon (A : Set ℕ)) {v : ℕ} (hlt : ∀ x ∈ A, x < v)
    (hok : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, v + a ≠ b + c) : IsSidon ((A ∪ {v} : Finset ℕ) : Set ℕ) := by
  intro i₁ h1 j₁ h2 i₂ h3 j₂ h4 e
  simp only [coe_union, coe_singleton, Set.mem_union, mem_coe, Set.mem_singleton_iff] at h1 h2 h3 h4
  have hok' : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, v + a = b + c → False := fun a ha b hb c hc e => hok a ha b hb c hc e
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
  · exact hA i₁ h1 j₁ h2 i₂ h3 j₂ h4 e
  all_goals (try subst h1); (try subst h2); (try subst h3); (try subst h4)
  all_goals first
    | omega
    | (have := hlt _ h1; omega)
    | (have := hlt _ h2; omega)
    | (have := hlt _ h3; omega)
    | (have := hlt _ h4; omega)
    | (have := hlt _ h1; have := hlt _ h2; omega)
    | (have := hlt _ h3; have := hlt _ h4; omega)
    | (have := hlt _ h1; have := hlt _ h3; omega)
    | (have := hlt _ h2; have := hlt _ h4; omega)
    | (have := hlt _ h1; have := hlt _ h4; omega)
    | (have := hlt _ h2; have := hlt _ h3; omega)
    | exact (hok' _ h1 _ h2 _ h3 (by omega)).elim
    | exact (hok' _ h1 _ h2 _ h4 (by omega)).elim
    | exact (hok' _ h1 _ h3 _ h2 (by omega)).elim
    | exact (hok' _ h1 _ h3 _ h4 (by omega)).elim
    | exact (hok' _ h1 _ h4 _ h2 (by omega)).elim
    | exact (hok' _ h1 _ h4 _ h3 (by omega)).elim
    | exact (hok' _ h2 _ h1 _ h3 (by omega)).elim
    | exact (hok' _ h2 _ h1 _ h4 (by omega)).elim
    | exact (hok' _ h2 _ h3 _ h1 (by omega)).elim
    | exact (hok' _ h2 _ h3 _ h4 (by omega)).elim
    | exact (hok' _ h2 _ h4 _ h1 (by omega)).elim
    | exact (hok' _ h2 _ h4 _ h3 (by omega)).elim
    | exact (hok' _ h3 _ h1 _ h2 (by omega)).elim
    | exact (hok' _ h3 _ h1 _ h4 (by omega)).elim
    | exact (hok' _ h3 _ h2 _ h1 (by omega)).elim
    | exact (hok' _ h3 _ h2 _ h4 (by omega)).elim
    | exact (hok' _ h3 _ h4 _ h1 (by omega)).elim
    | exact (hok' _ h3 _ h4 _ h2 (by omega)).elim
    | exact (hok' _ h4 _ h1 _ h2 (by omega)).elim
    | exact (hok' _ h4 _ h1 _ h3 (by omega)).elim
    | exact (hok' _ h4 _ h2 _ h1 (by omega)).elim
    | exact (hok' _ h4 _ h2 _ h3 (by omega)).elim
    | exact (hok' _ h4 _ h3 _ h1 (by omega)).elim
    | exact (hok' _ h4 _ h3 _ h2 (by omega)).elim

lemma aux_succ_eq (k : ℕ) (A : Finset ℕ) (hA : (greedySidon.aux k).1.1 = A) (hne : A.Nonempty) (v : ℕ)
    (hv : A.max' hne < v) (hok : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, v + a ≠ b + c)
    (hmin : ∀ m, A.max' hne < m → m < v → ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, m + a = b + c) :
    (greedySidon.aux (k + 1)).1.1 = A ∪ {v} ∧ (greedySidon.aux (k + 1)).2 = v := by
  subst hA
  have hlt : ∀ x ∈ (greedySidon.aux k).1.1, x < v := fun x hx => lt_of_le_of_lt (le_max' _ x hx) hv
  have key : (greedySidon.go (greedySidon.aux k).1.1 (greedySidon.aux k).1.2
      ((greedySidon.aux k).1.1.max' hne + 1)).1 = v := by
    unfold greedySidon.go
    rw [dif_pos hne]
    simp only
    rw [Nat.find_eq_iff]
    refine ⟨⟨by omega, fun hm => absurd (hlt v hm) (lt_irrefl v), sidon_insert (greedySidon.aux k).1.2 hlt hok⟩, ?_⟩
    rintro n hn ⟨hn1, hn2, hn3⟩
    obtain ⟨a, ha, b, hb, c, hc, e⟩ := hmin n (by omega) hn
    have hbn := le_max' _ b hb
    have hcn := le_max' _ c hc
    have := hn3 n (by simp) b (by simp [hb]) a (by simp [ha]) c (by simp [hc]) e
    omega
  rw [greedySidon.aux]
  dsimp only
  rw [dif_pos hne, key]
  exact ⟨rfl, rfl⟩

end S340

namespace S340

def maskOf : List ℕ → ℕ
  | [] => 0
  | x :: l => maskOf l ||| (1 <<< x)

def sumMaskAux (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: l => sumMaskAux m l ||| (m <<< x)

def sumMask (l : List ℕ) : ℕ := sumMaskAux (maskOf l) l

lemma testBit_shl_iff (m x i : ℕ) : (m <<< x).testBit i = true ↔ x ≤ i ∧ m.testBit (i - x) = true := by
  rw [Nat.testBit_shiftLeft]; simp

lemma testBit_maskOf (l : List ℕ) (i : ℕ) : (maskOf l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [maskOf, Nat.zero_testBit]
  | cons x l ih =>
    simp only [maskOf, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.one_shiftLeft, Nat.testBit_two_pow,
      decide_eq_true_eq, List.mem_cons]
    tauto

lemma testBit_sumMaskAux (m : ℕ) (l : List ℕ) (i : ℕ) :
    (sumMaskAux m l).testBit i = true ↔ ∃ x ∈ l, x ≤ i ∧ m.testBit (i - x) = true := by
  induction l with
  | nil => simp [sumMaskAux, Nat.zero_testBit]
  | cons x l ih =>
    simp only [sumMaskAux, Nat.testBit_lor, Bool.or_eq_true, ih, testBit_shl_iff, List.mem_cons]
    constructor
    · rintro (⟨y, hy, h⟩ | h)
      · exact ⟨y, Or.inr hy, h⟩
      · exact ⟨x, Or.inl rfl, h⟩
    · rintro ⟨y, hy | hy, h⟩
      · subst hy; exact Or.inr h
      · exact Or.inl ⟨y, hy, h⟩

lemma testBit_sumMask (l : List ℕ) (i : ℕ) :
    (sumMask l).testBit i = true ↔ ∃ b ∈ l, ∃ c ∈ l, b + c = i := by
  rw [sumMask, testBit_sumMaskAux]
  constructor
  · rintro ⟨x, hx, hxi, h⟩
    rw [testBit_maskOf] at h
    exact ⟨i - x, h, x, hx, by omega⟩
  · rintro ⟨b, hb, c, hc, rfl⟩
    refine ⟨c, hc, by omega, ?_⟩
    rw [testBit_maskOf, Nat.add_sub_cancel]; exact hb

/-- `true` certifies that no `v + a` (a ∈ l) is a sum of two elements of `l`. -/
def okB (mA S v : ℕ) : Bool := (mA <<< v) &&& S == 0

/-- `true` certifies a collision `m + a = b + c`. -/
def rejB (mA S m : ℕ) : Bool := (mA <<< m) &&& S != 0

lemma okB_spec {l : List ℕ} {v : ℕ} (h : okB (maskOf l) (sumMask l) v = true) :
    ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, v + a ≠ b + c := by
  intro a ha b hb c hc e
  simp only [okB, beq_iff_eq] at h
  have h1 : ((maskOf l <<< v) &&& sumMask l).testBit (v + a) = true := by
    rw [Nat.testBit_land, Bool.and_eq_true, testBit_shl_iff, testBit_sumMask, testBit_maskOf]
    exact ⟨⟨by omega, by rw [Nat.add_sub_cancel_left]; exact ha⟩, b, hb, c, hc, e.symm⟩
  rw [h, Nat.zero_testBit] at h1
  exact Bool.false_ne_true h1

lemma rejB_spec {l : List ℕ} {m : ℕ} (h : rejB (maskOf l) (sumMask l) m = true) :
    ∃ a ∈ l, ∃ b ∈ l, ∃ c ∈ l, m + a = b + c := by
  simp only [rejB, bne_iff_ne, ne_eq] at h
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h
  rw [Nat.testBit_land, Bool.and_eq_true, testBit_shl_iff, testBit_sumMask, testBit_maskOf] at hi
  obtain ⟨⟨hmi, ha⟩, b, hb, c, hc, e⟩ := hi
  exact ⟨i - m, ha, b, hb, c, hc, by omega⟩

end S340

namespace S340
open Finset

def rejRange (mA S : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, n + 1 => rejB mA S lo && rejRange mA S (lo + 1) n

lemma rejRange_spec {mA S : ℕ} : ∀ {n lo : ℕ}, rejRange mA S lo n = true →
    ∀ m, lo ≤ m → m < lo + n → rejB mA S m = true := by
  intro n
  induction n with
  | zero => intro lo _ m h1 h2; omega
  | succ n ih =>
    intro lo h m h1 h2
    simp only [rejRange, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact h.1
    · exact ih h.2 m h1 (by omega)

def stepB (L : List ℕ) (k : ℕ) : Bool :=
  let A := L.take (k + 1)
  let M := L.getD k 0
  let v := L.getD (k + 1) 0
  A.all (fun x => decide (x ≤ M)) && decide (M ∈ A) && decide (M < v) &&
    decide (L.take (k + 2) = A ++ [v]) &&
    okB (maskOf A) (sumMask A) v && rejRange (maskOf A) (sumMask A) (M + 1) (v - M - 1)

def allSteps (L : List ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => stepB L k && allSteps L k

lemma allSteps_spec {L : List ℕ} {N : ℕ} (h : allSteps L N = true) : ∀ k < N, stepB L k = true := by
  induction N with
  | zero => intro k hk; omega
  | succ N ih =>
    simp only [allSteps, Bool.and_eq_true] at h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h1 | rfl
    · exact ih h.2 k h1
    · exact h.1

theorem aux_eq_of_check (L : List ℕ) (N : ℕ) (h0 : L.take 1 = [1]) (h : allSteps L N = true) :
    ∀ k ≤ N, (greedySidon.aux k).1.1 = (L.take (k + 1)).toFinset ∧ (greedySidon.aux k).2 = L.getD k 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [h0]
    have : L.getD 0 0 = 1 := by
      cases L with
      | nil => simp at h0
      | cons a t => simp at h0; simp [h0]
    rw [this]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨ih1, _⟩ := ih (by omega)
    have hs := allSteps_spec h k (by omega)
    simp only [stepB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
    obtain ⟨⟨⟨⟨⟨hle, hM⟩, hMv⟩, htake⟩, hok⟩, hrej⟩ := hs
    set A := L.take (k + 1)
    set M := L.getD k 0
    set v := L.getD (k + 1) 0
    have hne : A.toFinset.Nonempty := ⟨M, List.mem_toFinset.mpr hM⟩
    have hmax : A.toFinset.max' hne = M :=
      le_antisymm (Finset.max'_le _ _ _ fun x hx => hle x (List.mem_toFinset.mp hx))
        (Finset.le_max' _ _ (List.mem_toFinset.mpr hM))
    have := aux_succ_eq k A.toFinset ih1 hne v (by rw [hmax]; exact hMv)
      (by
        intro a ha b hb c hc
        exact okB_spec hok a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) c (List.mem_toFinset.mp hc))
      (by
        intro m hm1 hm2
        rw [hmax] at hm1
        obtain ⟨a, ha, b, hb, c, hc, e⟩ := rejB_spec (rejRange_spec hrej m (by omega) (by omega))
        exact ⟨a, List.mem_toFinset.mpr ha, b, List.mem_toFinset.mpr hb, c, List.mem_toFinset.mpr hc, e⟩)
    refine ⟨?_, this.2⟩
    rw [this.1, show k + 1 + 1 = k + 2 by omega, htake, List.toFinset_append]
    simp

end S340

namespace S340

def L : List ℕ := [1,2,4,8,13,21,31,45,66,81,97,123,148,182,204,252,290,361,401,475,565,593,662,775,822,916,970,1016,1159,1312,1395,1523,1572,1821,1896,2029,2254,2379,2510,2780,2925,3155,3354,3591,3797,3998,4297,4433,4779,4851,5123,5243,5298,5751,5998,6374,6801,6925,7460,7547,7789,8220,8503,8730,8942,9882,10200,10587,10898,11289,11614,11876,12034,12931,13394,14047,14534,14901,15166,15688,15972,16619,17355,17932,18845,19071,19631,19670,20722,21948,22526,23291,23564,23881,24596,24768,25631,26037,26255,27219,28566,29775,30094,31311,32217,32620,32912,34277,35330,35469,36204,38647,39160,39223,39943,40800,41882,42549,43394,44879,45907,47421,47512,48297,50064,50902,52703,52764]

theorem check : allSteps L 127 = true := by decide +kernel

def ex : List ℕ := [33, 88, 98, 99, 105, 106, 112, 126, 130, 132, 134, 150, 152, 154, 156, 162, 163, 165]

def wit : List (ℕ × ℕ × ℕ) := [(1, 1, 0), (2, 2, 1), (3, 2, 0), (4, 3, 2), (5, 4, 3), (6, 3, 1), (7, 3, 0), (8, 5, 4), (9, 4, 2), (10, 6, 5), (11, 4, 1), (12, 4, 0), (13, 5, 3), (14, 7, 6), (15, 9, 8), (16, 10, 9), (17, 5, 2), (18, 6, 4), (19, 5, 1), (20, 5, 0), (21, 8, 7), (22, 14, 13), (23, 6, 3), (24, 7, 5), (25, 12, 11), (26, 11, 10), (27, 6, 2), (28, 21, 20), (29, 6, 1), (30, 6, 0), (31, 10, 8), (32, 7, 4), (34, 13, 12), (35, 8, 6), (36, 9, 7), (37, 7, 3), (38, 16, 15), (39, 87, 86), (40, 18, 17), (41, 7, 2), (42, 11, 9), (43, 7, 1), (44, 7, 0), (45, 8, 5), (46, 27, 26), (47, 24, 23), (48, 15, 14), (49, 32, 31), (50, 9, 6), (51, 12, 10), (52, 10, 7), (53, 8, 4), (54, 26, 25), (55, 52, 51), (56, 14, 12), (57, 11, 8), (58, 8, 3), (59, 13, 11), (60, 9, 5), (61, 127, 126), (62, 8, 2), (63, 113, 112), (64, 8, 1), (65, 8, 0), (66, 10, 6), (67, 12, 9), (68, 9, 4), (69, 22, 21), (70, 15, 13), (71, 17, 16), (72, 49, 48), (73, 9, 3), (74, 19, 18), (75, 34, 33), (76, 10, 5), (77, 9, 2), (78, 11, 7), (79, 9, 1), (80, 9, 0), (81, 14, 11), (82, 12, 8), (83, 30, 29), (84, 10, 4), (85, 13, 10), (86, 16, 14), (87, 59, 58), (89, 10, 3), (90, 20, 19), (91, 122, 121), (92, 11, 6), (93, 10, 2), (94, 25, 24), (95, 10, 1), (96, 10, 0), (97, 22, 20), (100, 27, 25), (101, 13, 9), (102, 11, 5), (103, 12, 7), (104, 15, 12), (107, 14, 10), (108, 16, 13), (109, 17, 15), (110, 11, 4), (111, 18, 16), (113, 23, 22), (114, 19, 17), (115, 11, 3), (116, 13, 8), (117, 12, 6), (118, 21, 19), (119, 11, 2), (120, 51, 50), (121, 11, 1), (122, 11, 0), (123, 14, 9), (124, 57, 56), (125, 37, 36), (127, 12, 5), (128, 31, 30), (129, 15, 11), (131, 38, 37), (133, 35, 34), (135, 12, 4), (136, 47, 46), (137, 13, 7), (138, 14, 8), (139, 109, 108), (140, 12, 3), (141, 25, 23), (142, 16, 12), (143, 28, 27), (144, 12, 2), (145, 40, 39), (146, 12, 1), (147, 12, 0), (148, 26, 24), (149, 18, 15), (151, 13, 6), (153, 29, 28), (155, 15, 10), (157, 17, 14), (158, 72, 71), (159, 14, 7), (160, 24, 22), (161, 13, 5), (164, 20, 18)]

def diffOK : Bool :=
  (List.range' 1 165).all fun d => decide (d ∈ ex) ||
    wit.any fun w => w.1 == d && decide (w.2.1 ≤ 127) && decide (w.2.2 ≤ 127) &&
      L.getD w.2.1 0 == L.getD w.2.2 0 + d

theorem diff_check : diffOK = true := by decide +kernel

theorem values : ∀ n ≤ 127, Finset.greedySidon n = L.getD n 0 := fun n hn =>
  (aux_eq_of_check L 127 (by decide) check n hn).2

end S340

open scoped Pointwise
open S340 in
theorem erdos_340_greedy_sidon_differences :
    (∀ n ≤ 127, Finset.greedySidon n = [1,2,4,8,13,21,31,45,66,81,97,123,148,182,204,252,290,361,401,475,565,593,662,775,822,916,970,1016,1159,1312,1395,1523,1572,1821,1896,2029,2254,2379,2510,2780,2925,3155,3354,3591,3797,3998,4297,4433,4779,4851,5123,5243,5298,5751,5998,6374,6801,6925,7460,7547,7789,8220,8503,8730,8942,9882,10200,10587,10898,11289,11614,11876,12034,12931,13394,14047,14534,14901,15166,15688,15972,16619,17355,17932,18845,19071,19631,19670,20722,21948,22526,23291,23564,23881,24596,24768,25631,26037,26255,27219,28566,29775,30094,31311,32217,32620,32912,34277,35330,35469,36204,38647,39160,39223,39943,40800,41882,42549,43394,44879,45907,47421,47512,48297,50064,50902,52703,52764].getD n 0) ∧
    (∀ d : ℕ, 1 ≤ d → d ≤ 165 → d ∉ ({33, 88, 98, 99, 105, 106, 112, 126, 130, 132, 134, 150, 152, 154, 156, 162, 163, 165} : Finset ℕ) →
      d ∈ Set.range Finset.greedySidon - Set.range Finset.greedySidon) := by
  refine ⟨values, ?_⟩
  intro d hd1 hd2 hdex
  have h := diff_check
  simp only [diffOK, List.all_eq_true, List.mem_range', Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq] at h
  rcases h d ⟨d - 1, by omega, by omega⟩ with h | ⟨⟨d', i, j⟩, _, ⟨⟨⟨hd', hi⟩, hj⟩, e⟩⟩
  · exact absurd (by simpa [ex] using h) hdex
  · simp only at hd' hi hj e
    subst hd'
    refine ⟨Finset.greedySidon i, ⟨i, rfl⟩, Finset.greedySidon j, ⟨j, rfl⟩, ?_⟩
    simp only
    rw [values i hi, values j hj, e]
    omega
