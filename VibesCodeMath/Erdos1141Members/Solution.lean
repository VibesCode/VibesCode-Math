module

public import Mathlib
public import FormalConjectures.ErdosProblems.«1141»

@[expose] public section

namespace S1141

def ps : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
def P : ℕ := 614889782588491410

def comp (r : ℕ) : Bool :=
  Nat.blt r 2 || (Nat.blt 1 (Nat.gcd r P) && (Nat.blt (Nat.gcd r P) r ||
    ps.any (fun p => Nat.ble 2 p && Nat.beq (r % p) 0 && Nat.blt p r)))

lemma comp_spec {r : ℕ} (h : comp r = true) : ¬ r.Prime := by
  intro hp
  simp only [comp, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq,
    List.any_eq_true] at h
  rcases h with h | ⟨h1, h2 | ⟨p, -, ⟨h2, h3⟩, h4⟩⟩
  · exact absurd hp.two_le (by omega)
  · rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left r P) with h | h <;> omega
  · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega

def wit (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | k, f + 1 => (Nat.blt (k * k) n && Nat.beq (Nat.gcd n k) 1 && comp (n - k * k)) || wit n (k + 1) f

lemma wit_spec (n : ℕ) : ∀ f k, wit n k f = true → ¬ Erdos1141.Erdos1141Prop n := by
  intro f
  induction f with
  | zero => intro k h; simp [wit] at h
  | succ f ih =>
    intro k h
    simp only [wit, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · intro hP
      have hp := hP k (by rw [pow_two]; exact h1) h2
      rw [pow_two] at hp
      exact comp_spec h3 hp
    · exact ih _ h

def hardOK (t : ℕ × ℕ × ℕ) : Bool :=
  decide (t.2.1 * t.2.1 < t.1) && Nat.gcd t.1 t.2.1 == 1 && decide (2 ≤ t.2.2) &&
    decide (t.2.2 < t.1 - t.2.1 * t.2.1) && (t.1 - t.2.1 * t.2.1) % t.2.2 == 0

lemma hardOK_spec {t : ℕ × ℕ × ℕ} (h : hardOK t = true) : ¬ Erdos1141.Erdos1141Prop t.1 := by
  intro hP
  simp only [hardOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hp := hP t.2.1 (by rw [pow_two]; exact h1) h2
  rw [pow_two] at hp
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h5) with h | h <;> omega

def M : List ℕ := [0, 3, 4, 6, 8, 12, 14, 18, 20, 24, 30, 32, 38, 42, 48, 54, 60, 62, 68, 72, 80, 84, 90, 98, 108, 110, 132, 138, 140, 150, 180, 182, 198, 252, 318, 360, 398, 468, 570, 572, 930, 1722]
def H : List (ℕ × ℕ × ℕ) := [(5180, 17, 67), (6888, 1, 71), (15498, 17, 67), (20720, 3, 139), (27552, 13, 139), (43050, 13, 137), (46620, 17, 107), (54372, 13, 67), (61992, 13, 211), (82880, 1, 67), (84378, 5, 67), (91538, 1, 239), (103298, 1, 53), (110208, 1, 191), (125718, 13, 223), (127718, 5, 149), (129500, 13, 283), (130682, 3, 149), (139482, 1, 101), (144942, 11, 97), (169070, 3, 293), (172200, 17, 353), (186480, 11, 157), (188898, 1, 109), (189642, 1, 71), (206258, 1, 239), (208362, 1, 139), (217488, 1, 79), (238262, 3, 89), (247968, 1, 67), (253820, 9, 89), (254330, 3, 263), (259668, 19, 349), (277298, 3, 149), (291018, 1, 233), (314522, 1, 409), (315180, 7, 79), (331520, 9, 431), (337512, 11, 61), (341502, 11, 337), (363998, 1, 239), (366152, 1, 227), (373742, 1, 97), (387450, 37, 233), (403730, 11, 173), (405132, 1, 149), (412158, 13, 167), (413192, 1, 101), (419580, 13, 79), (430022, 1, 487), (440832, 13, 101), (452042, 7, 127), (461390, 1, 439), (465548, 1, 71), (471308, 1, 179), (489348, 1, 571), (497658, 1, 107), (498440, 3, 61), (502872, 1, 157), (505148, 1, 107), (508892, 1, 281), (510872, 1, 193), (517062, 5, 191), (518000, 11, 113), (522728, 1, 463), (532110, 1, 409), (536802, 11, 317), (549590, 3, 463), (557928, 11, 139), (579768, 1, 53), (594978, 13, 211), (596802, 1, 199), (598388, 11, 79), (621642, 29, 523), (621948, 1, 223), (626100, 1, 101), (626780, 1, 173), (634938, 5, 179), (641262, 5, 239), (671690, 1, 359), (676280, 3, 599), (688478, 3, 727), (688800, 19, 709), (701498, 15, 383), (708342, 1, 151), (710918, 5, 137), (720590, 1, 271), (745920, 1, 239), (755592, 1, 211), (758568, 1, 359), (759402, 11, 263), (783230, 1, 137), (823842, 5, 59), (825032, 1, 263), (829730, 7, 659), (833448, 1, 263), (845382, 13, 397), (856148, 5, 79), (869952, 7, 167), (875420, 3, 61), (904118, 3, 269), (904508, 1, 89), (905478, 11, 251), (910938, 1, 293), (919100, 1, 127), (929682, 1, 193), (946172, 1, 61), (953048, 1, 251), (957242, 3, 53), (971102, 1, 743), (991872, 5, 983), (1007732, 5, 631), (1010378, 1, 227), (1011218, 3, 239), (1015230, 1, 71), (1015280, 1, 631), (1017320, 7, 587)]

def other (n : ℕ) : Bool := decide (n ∈ M) || H.any (fun t => t.1 == n && hardOK t)

lemma other_spec {n : ℕ} (h : other n = true) : n ∈ M ∨ ¬ Erdos1141.Erdos1141Prop n := by
  simp only [other, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨t, -, h1, h2⟩
  · exact Or.inl h
  · right; rw [← h1]; exact hardOK_spec h2

def rng : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, c + 1 => (wit lo 0 400 || other lo) && rng (lo + 1) c

lemma rng_spec : ∀ c lo, rng lo c = true → ∀ n, lo ≤ n → n < lo + c →
    n ∈ M ∨ ¬ Erdos1141.Erdos1141Prop n := by
  intro c
  induction c with
  | zero => intro lo _ n h1 h2; omega
  | succ c ih =>
    intro lo h n h1 h2
    simp only [rng, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · rcases h.1 with h | h
      · exact Or.inr (wit_spec _ _ _ h)
      · exact other_spec h
    · exact ih _ h.2 n h1 (by omega)

/-- trial division, valid for p < 43 * 43 -/
def isPr (p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < 1849) &&
    (List.range 43).all (fun d => decide (d < 2) || decide (p < d * d) || p % d != 0)

lemma isPr_spec {p : ℕ} (h : isPr p = true) : p.Prime := by
  simp only [isPr, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h1, fun m hm hms hdvd => ?_⟩
  have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
  have hm43 : m < 43 := by
    by_contra hh; push Not at hh
    have : 43 * 43 ≤ m * m := Nat.mul_le_mul hh hh
    omega
  rcases h3 m hm43 with (h | h) | h
  · omega
  · omega
  · exact h (Nat.mod_eq_zero_of_dvd hdvd)

def memK (m : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | k, f + 1 => (decide (m ≤ k * k) || Nat.gcd m k != 1 || isPr (m - k * k)) && memK m (k + 1) f

lemma memK_spec (m : ℕ) : ∀ f k, memK m k f = true → ∀ j, k ≤ j → j < k + f →
    j * j < m → Nat.gcd m j = 1 → (m - j * j).Prime := by
  intro f
  induction f with
  | zero => intro k _ j h1 h2; omega
  | succ f ih =>
    intro k h j h1 h2 h3 h4
    simp only [memK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · rcases h.1 with (h | h) | h
      · omega
      · exact absurd h4 h
      · exact isPr_spec h
    · exact ih _ h.2 j h1 (by omega) h3 h4

lemma memOK {m : ℕ} (hm : m ≤ 1849) (h : memK m 0 43 = true) : Erdos1141.Erdos1141Prop m := by
  intro k hk hc
  have hk43 : k < 43 := by
    by_contra hh; push Not at hh
    have : 43 * 43 ≤ k * k := Nat.mul_le_mul hh hh
    rw [pow_two] at hk; omega
  rw [pow_two] at hk ⊢
  exact memK_spec m 43 0 h k (Nat.zero_le _) (by omega) hk hc

def allMem : List ℕ → Bool
  | [] => true
  | m :: l => decide (m ≤ 1849) && memK m 0 43 && allMem l

lemma allMem_spec : ∀ l, allMem l = true → ∀ m ∈ l, Erdos1141.Erdos1141Prop m := by
  intro l
  induction l with
  | nil => intro _ m hm; simp at hm
  | cons a l ih =>
    intro h m hm
    simp only [allMem, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact memOK h.1.1 h.1.2
    · exact ih h.2 m hm
theorem mem_ok : allMem M = true := by decide +kernel

def rng6 : ℕ → ℕ → Bool
  | _, 0 => true
  | m, c + 1 => (wit (6 * m) 0 400 || other (6 * m)) && (wit (6 * m + 2) 0 400 || other (6 * m + 2)) &&
      rng6 (m + 1) c

lemma good_of {n : ℕ} (h : (wit n 0 400 || other n) = true) : n ∈ M ∨ ¬ Erdos1141.Erdos1141Prop n := by
  rcases Bool.or_eq_true _ _ |>.mp h with h | h
  · exact Or.inr (wit_spec _ _ _ h)
  · exact other_spec h

lemma rng6_spec : ∀ c m, rng6 m c = true → ∀ j, m ≤ j → j < m + c →
    (6 * j ∈ M ∨ ¬ Erdos1141.Erdos1141Prop (6 * j)) ∧
      (6 * j + 2 ∈ M ∨ ¬ Erdos1141.Erdos1141Prop (6 * j + 2)) := by
  intro c
  induction c with
  | zero => intro m _ j h1 h2; omega
  | succ c ih =>
    intro m h j h1 h2
    simp only [rng6, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact ⟨good_of h.1.1, good_of h.1.2⟩
    · exact ih _ h.2 j h1 (by omega)

/-- k = 1: n − 1 has a factor q ≥ 2 below it. -/
lemma not_prop_k1 {n q : ℕ} (hq : 2 ≤ q) (hd : q ∣ n - 1) (hlt : q < n - 1) :
    ¬ Erdos1141.Erdos1141Prop n := by
  intro hP
  have hp := hP 1 (by omega) (Nat.coprime_one_right n)
  rw [one_pow] at hp
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

theorem good_all (N C : ℕ) (hC : 0 < C) (hch : ∀ i < N, rng6 (i * C) C = true) (hs : rng 0 12 = true) :
    ∀ n, n < 6 * (N * C) → n ∈ M ∨ ¬ Erdos1141.Erdos1141Prop n := by
  intro n hn
  by_cases h12 : n < 12
  · exact rng_spec 12 0 hs n (Nat.zero_le _) (by omega)
  have hj : n / 6 / C < N := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc n < 6 * (N * C) := hn
      _ = N * (6 * C) := by ring
  have hlo : n / 6 / C * C ≤ n / 6 := Nat.div_mul_le_self _ _
  have hhi : n / 6 < n / 6 / C * C + C := by
    have := Nat.lt_div_mul_add (a := n / 6) hC; linarith
  have key := rng6_spec C _ (hch _ hj) (n / 6) hlo hhi
  have hmod : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have e : n = 6 * (n / 6) + n % 6 := (Nat.div_add_mod n 6).symm
  interval_cases hr : n % 6
  · rw [e, Nat.add_zero]; exact key.1
  · exact Or.inr (not_prop_k1 (q := 2) le_rfl (by omega) (by omega))
  · rw [e]; exact key.2
  · exact Or.inr (not_prop_k1 (q := 2) le_rfl (by omega) (by omega))
  · exact Or.inr (not_prop_k1 (q := 3) (by norm_num) (by omega) (by omega))
  · exact Or.inr (not_prop_k1 (q := 2) le_rfl (by omega) (by omega))

theorem small : rng 0 12 = true := by decide +kernel

theorem c0 : rng6 0 5000 = true := by decide +kernel
theorem c1 : rng6 5000 5000 = true := by decide +kernel
theorem c2 : rng6 10000 5000 = true := by decide +kernel
theorem c3 : rng6 15000 5000 = true := by decide +kernel
theorem c4 : rng6 20000 5000 = true := by decide +kernel
theorem c5 : rng6 25000 5000 = true := by decide +kernel
theorem c6 : rng6 30000 5000 = true := by decide +kernel
theorem c7 : rng6 35000 5000 = true := by decide +kernel
theorem c8 : rng6 40000 5000 = true := by decide +kernel
theorem c9 : rng6 45000 5000 = true := by decide +kernel
theorem c10 : rng6 50000 5000 = true := by decide +kernel
theorem c11 : rng6 55000 5000 = true := by decide +kernel
theorem c12 : rng6 60000 5000 = true := by decide +kernel
theorem c13 : rng6 65000 5000 = true := by decide +kernel
theorem c14 : rng6 70000 5000 = true := by decide +kernel
theorem c15 : rng6 75000 5000 = true := by decide +kernel
theorem c16 : rng6 80000 5000 = true := by decide +kernel
theorem c17 : rng6 85000 5000 = true := by decide +kernel
theorem c18 : rng6 90000 5000 = true := by decide +kernel
theorem c19 : rng6 95000 5000 = true := by decide +kernel
theorem c20 : rng6 100000 5000 = true := by decide +kernel
theorem c21 : rng6 105000 5000 = true := by decide +kernel
theorem c22 : rng6 110000 5000 = true := by decide +kernel
theorem c23 : rng6 115000 5000 = true := by decide +kernel
theorem c24 : rng6 120000 5000 = true := by decide +kernel
theorem c25 : rng6 125000 5000 = true := by decide +kernel
theorem c26 : rng6 130000 5000 = true := by decide +kernel
theorem c27 : rng6 135000 5000 = true := by decide +kernel
theorem c28 : rng6 140000 5000 = true := by decide +kernel
theorem c29 : rng6 145000 5000 = true := by decide +kernel
theorem c30 : rng6 150000 5000 = true := by decide +kernel
theorem c31 : rng6 155000 5000 = true := by decide +kernel
theorem c32 : rng6 160000 5000 = true := by decide +kernel
theorem c33 : rng6 165000 5000 = true := by decide +kernel

theorem chunks : ∀ i < 34, rng6 (i * 5000) 5000 = true := by
  intro i hi
  interval_cases i
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31
  · exact c32
  · exact c33

theorem main_iff : ∀ n ≤ 1000000, (Erdos1141.Erdos1141Prop n ↔ n ∈ M) := by
  intro n hn
  constructor
  · intro hP
    rcases good_all 34 5000 (by norm_num) chunks small n (by norm_num; omega) with h | h
    · exact h
    · exact absurd hP h
  · intro h; exact allMem_spec M mem_ok n h

end S1141

theorem erdos_1141_members_up_to_million :
    ∀ n : ℕ, n ≤ 1000000 → (Erdos1141.Erdos1141Prop n ↔ n ∈ ([0, 3, 4, 6, 8, 12, 14, 18, 20, 24, 30,
      32, 38, 42, 48, 54, 60, 62, 68, 72, 80, 84, 90, 98, 108, 110, 132, 138, 140, 150, 180, 182,
      198, 252, 318, 360, 398, 468, 570, 572, 930, 1722] : List ℕ)) := fun n hn => S1141.main_iff n hn
