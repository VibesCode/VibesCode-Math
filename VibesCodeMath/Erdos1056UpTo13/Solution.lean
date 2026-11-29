module

public import Mathlib
public import FormalConjectures.ErdosProblems.«1056»

@[expose] public section

namespace W13

def pm (p a : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | L + 1 => pm p a L * (a + L) % p

lemma prod_mod (p a L c : ℕ) (h : a + L = c) : (∏ x ∈ Finset.Ico a c, x) % p = pm p a L := by
  subst h
  induction L with
  | zero => simp [pm]
  | succ L ih =>
    rw [← add_assoc, Finset.prod_Ico_succ_top (by omega), pm, Nat.mul_mod, ih, Nat.mul_mod_mod]

lemma split (p a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    (∏ x ∈ Finset.Ico a c, x) % p = ((∏ x ∈ Finset.Ico a b, x) % p * ((∏ x ∈ Finset.Ico b c, x) % p)) % p := by
  rw [← Finset.prod_Ico_consecutive _ hab hbc, Nat.mul_mod]

theorem piece0 : (∏ x ∈ Finset.Ico 653599 678599, x) % 2374649 = 1754931 := by
  rw [prod_mod 2374649 653599 25000 678599 rfl]; decide +kernel

theorem piece1 : (∏ x ∈ Finset.Ico 678599 689780, x) % 2374649 = 2022677 := by
  rw [prod_mod 2374649 678599 11181 689780 rfl]; decide +kernel

theorem iv0 : (∏ x ∈ Finset.Ico 653599 689780, x) ≡ 1 [MOD 2374649] := by
  unfold Nat.ModEq
  rw [split 2374649 653599 678599 689780 (by norm_num) (by norm_num), piece0, piece1]

theorem piece2 : (∏ x ∈ Finset.Ico 689780 714780, x) % 2374649 = 2227290 := by
  rw [prod_mod 2374649 689780 25000 714780 rfl]; decide +kernel

theorem piece3 : (∏ x ∈ Finset.Ico 714780 739780, x) % 2374649 = 1844293 := by
  rw [prod_mod 2374649 714780 25000 739780 rfl]; decide +kernel

theorem piece4 : (∏ x ∈ Finset.Ico 739780 764780, x) % 2374649 = 1875201 := by
  rw [prod_mod 2374649 739780 25000 764780 rfl]; decide +kernel

theorem piece5 : (∏ x ∈ Finset.Ico 764780 789780, x) % 2374649 = 584384 := by
  rw [prod_mod 2374649 764780 25000 789780 rfl]; decide +kernel

theorem piece6 : (∏ x ∈ Finset.Ico 789780 789934, x) % 2374649 = 2350017 := by
  rw [prod_mod 2374649 789780 154 789934 rfl]; decide +kernel

theorem iv1 : (∏ x ∈ Finset.Ico 689780 789934, x) ≡ 1 [MOD 2374649] := by
  unfold Nat.ModEq
  rw [split 2374649 689780 714780 789934 (by norm_num) (by norm_num), piece2, split 2374649 714780 739780 789934 (by norm_num) (by norm_num), piece3, split 2374649 739780 764780 789934 (by norm_num) (by norm_num), piece4, split 2374649 764780 789780 789934 (by norm_num) (by norm_num), piece5, piece6]

theorem piece7 : (∏ x ∈ Finset.Ico 789934 814934, x) % 2374649 = 1581764 := by
  rw [prod_mod 2374649 789934 25000 814934 rfl]; decide +kernel

theorem piece8 : (∏ x ∈ Finset.Ico 814934 839934, x) % 2374649 = 1754543 := by
  rw [prod_mod 2374649 814934 25000 839934 rfl]; decide +kernel

theorem piece9 : (∏ x ∈ Finset.Ico 839934 845578, x) % 2374649 = 261057 := by
  rw [prod_mod 2374649 839934 5644 845578 rfl]; decide +kernel

theorem iv2 : (∏ x ∈ Finset.Ico 789934 845578, x) ≡ 1 [MOD 2374649] := by
  unfold Nat.ModEq
  rw [split 2374649 789934 814934 845578 (by norm_num) (by norm_num), piece7, split 2374649 814934 839934 845578 (by norm_num) (by norm_num), piece8, piece9]

theorem piece10 : (∏ x ∈ Finset.Ico 845578 869140, x) % 2374649 = 1 := by
  rw [prod_mod 2374649 845578 23562 869140 rfl]; decide +kernel

theorem iv3 : (∏ x ∈ Finset.Ico 845578 869140, x) ≡ 1 [MOD 2374649] := by
  unfold Nat.ModEq
  rw [piece10]

theorem piece11 : (∏ x ∈ Finset.Ico 869140 894140, x) % 2374649 = 483594 := by
  rw [prod_mod 2374649 869140 25000 894140 rfl]; decide +kernel

theorem piece12 : (∏ x ∈ Finset.Ico 894140 919140, x) % 2374649 = 420434 := by
  rw [prod_mod 2374649 894140 25000 919140 rfl]; decide +kernel

theorem piece13 : (∏ x ∈ Finset.Ico 919140 944140, x) % 2374649 = 1369217 := by
  rw [prod_mod 2374649 919140 25000 944140 rfl]; decide +kernel

theorem piece14 : (∏ x ∈ Finset.Ico 944140 946502, x) % 2374649 = 2176092 := by
  rw [prod_mod 2374649 944140 2362 946502 rfl]; decide +kernel

theorem iv4 : (∏ x ∈ Finset.Ico 869140 946502, x) ≡ 1 [MOD 2374649] := by
  unfold Nat.ModEq
  rw [split 2374649 869140 894140 946502 (by norm_num) (by norm_num), piece11, split 2374649 894140 919140 946502 (by norm_num) (by norm_num), piece12, split 2374649 919140 944140 946502 (by norm_num) (by norm_num), piece13, piece14]

theorem piece15 : (∏ x ∈ Finset.Ico 946502 950027, x) % 2374649 = 1 := by
  rw [prod_mod 2374649 946502 3525 950027 rfl]; decide +kernel

theorem iv5 : (∏ x ∈ Finset.Ico 946502 950027, x) ≡ 1 [MOD 2374649] := by
  unfold Nat.ModEq
  rw [piece15]

theorem piece16 : (∏ x ∈ Finset.Ico 950027 975027, x) % 2374649 = 763835 := by
  rw [prod_mod 2374649 950027 25000 975027 rfl]; decide +kernel

theorem piece17 : (∏ x ∈ Finset.Ico 975027 1000027, x) % 2374649 = 2152855 := by
  rw [prod_mod 2374649 975027 25000 1000027 rfl]; decide +kernel

theorem piece18 : (∏ x ∈ Finset.Ico 1000027 1025027, x) % 2374649 = 2147562 := by
  rw [prod_mod 2374649 1000027 25000 1025027 rfl]; decide +kernel

theorem piece19 : (∏ x ∈ Finset.Ico 1025027 1050027, x) % 2374649 = 2313885 := by
  rw [prod_mod 2374649 1025027 25000 1050027 rfl]; decide +kernel

theorem piece20 : (∏ x ∈ Finset.Ico 1050027 1075027, x) % 2374649 = 53227 := by
  rw [prod_mod 2374649 1050027 25000 1075027 rfl]; decide +kernel

theorem piece21 : (∏ x ∈ Finset.Ico 1075027 1100027, x) % 2374649 = 1282253 := by
  rw [prod_mod 2374649 1075027 25000 1100027 rfl]; decide +kernel

theorem piece22 : (∏ x ∈ Finset.Ico 1100027 1125027, x) % 2374649 = 1324282 := by
  rw [prod_mod 2374649 1100027 25000 1125027 rfl]; decide +kernel

theorem piece23 : (∏ x ∈ Finset.Ico 1125027 1150027, x) % 2374649 = 1735175 := by
  rw [prod_mod 2374649 1125027 25000 1150027 rfl]; decide +kernel

theorem piece24 : (∏ x ∈ Finset.Ico 1150027 1175027, x) % 2374649 = 1228645 := by
  rw [prod_mod 2374649 1150027 25000 1175027 rfl]; decide +kernel

theorem piece25 : (∏ x ∈ Finset.Ico 1175027 1200027, x) % 2374649 = 841557 := by
  rw [prod_mod 2374649 1175027 25000 1200027 rfl]; decide +kernel

theorem piece26 : (∏ x ∈ Finset.Ico 1200027 1225027, x) % 2374649 = 1808173 := by
  rw [prod_mod 2374649 1200027 25000 1225027 rfl]; decide +kernel

theorem piece27 : (∏ x ∈ Finset.Ico 1225027 1250027, x) % 2374649 = 1175207 := by
  rw [prod_mod 2374649 1225027 25000 1250027 rfl]; decide +kernel

theorem piece28 : (∏ x ∈ Finset.Ico 1250027 1275027, x) % 2374649 = 1222290 := by
  rw [prod_mod 2374649 1250027 25000 1275027 rfl]; decide +kernel

theorem piece29 : (∏ x ∈ Finset.Ico 1275027 1300027, x) % 2374649 = 285090 := by
  rw [prod_mod 2374649 1275027 25000 1300027 rfl]; decide +kernel

theorem piece30 : (∏ x ∈ Finset.Ico 1300027 1325027, x) % 2374649 = 1703946 := by
  rw [prod_mod 2374649 1300027 25000 1325027 rfl]; decide +kernel

theorem piece31 : (∏ x ∈ Finset.Ico 1325027 1350027, x) % 2374649 = 2322904 := by
  rw [prod_mod 2374649 1325027 25000 1350027 rfl]; decide +kernel

theorem piece32 : (∏ x ∈ Finset.Ico 1350027 1375027, x) % 2374649 = 564164 := by
  rw [prod_mod 2374649 1350027 25000 1375027 rfl]; decide +kernel

theorem piece33 : (∏ x ∈ Finset.Ico 1375027 1400027, x) % 2374649 = 1231842 := by
  rw [prod_mod 2374649 1375027 25000 1400027 rfl]; decide +kernel

theorem piece34 : (∏ x ∈ Finset.Ico 1400027 1410795, x) % 2374649 = 1930457 := by
  rw [prod_mod 2374649 1400027 10768 1410795 rfl]; decide +kernel

theorem iv6 : (∏ x ∈ Finset.Ico 950027 1410795, x) ≡ 1 [MOD 2374649] := by
  unfold Nat.ModEq
  rw [split 2374649 950027 975027 1410795 (by norm_num) (by norm_num), piece16, split 2374649 975027 1000027 1410795 (by norm_num) (by norm_num), piece17, split 2374649 1000027 1025027 1410795 (by norm_num) (by norm_num), piece18, split 2374649 1025027 1050027 1410795 (by norm_num) (by norm_num), piece19, split 2374649 1050027 1075027 1410795 (by norm_num) (by norm_num), piece20, split 2374649 1075027 1100027 1410795 (by norm_num) (by norm_num), piece21, split 2374649 1100027 1125027 1410795 (by norm_num) (by norm_num), piece22, split 2374649 1125027 1150027 1410795 (by norm_num) (by norm_num), piece23, split 2374649 1150027 1175027 1410795 (by norm_num) (by norm_num), piece24, split 2374649 1175027 1200027 1410795 (by norm_num) (by norm_num), piece25, split 2374649 1200027 1225027 1410795 (by norm_num) (by norm_num), piece26, split 2374649 1225027 1250027 1410795 (by norm_num) (by norm_num), piece27, split 2374649 1250027 1275027 1410795 (by norm_num) (by norm_num), piece28, split 2374649 1275027 1300027 1410795 (by norm_num) (by norm_num), piece29, split 2374649 1300027 1325027 1410795 (by norm_num) (by norm_num), piece30, split 2374649 1325027 1350027 1410795 (by norm_num) (by norm_num), piece31, split 2374649 1350027 1375027 1410795 (by norm_num) (by norm_num), piece32, split 2374649 1375027 1400027 1410795 (by norm_num) (by norm_num), piece33, piece34]

theorem piece35 : (∏ x ∈ Finset.Ico 1410795 1428148, x) % 2374649 = 1 := by
  rw [prod_mod 2374649 1410795 17353 1428148 rfl]; decide +kernel

theorem iv7 : (∏ x ∈ Finset.Ico 1410795 1428148, x) ≡ 1 [MOD 2374649] := by
  unfold Nat.ModEq
  rw [piece35]

theorem piece36 : (∏ x ∈ Finset.Ico 1428148 1453148, x) % 2374649 = 1491730 := by
  rw [prod_mod 2374649 1428148 25000 1453148 rfl]; decide +kernel

theorem piece37 : (∏ x ∈ Finset.Ico 1453148 1478148, x) % 2374649 = 241674 := by
  rw [prod_mod 2374649 1453148 25000 1478148 rfl]; decide +kernel

theorem piece38 : (∏ x ∈ Finset.Ico 1478148 1503148, x) % 2374649 = 2201472 := by
  rw [prod_mod 2374649 1478148 25000 1503148 rfl]; decide +kernel

theorem piece39 : (∏ x ∈ Finset.Ico 1503148 1505510, x) % 2374649 = 2317816 := by
  rw [prod_mod 2374649 1503148 2362 1505510 rfl]; decide +kernel

theorem iv8 : (∏ x ∈ Finset.Ico 1428148 1505510, x) ≡ 1 [MOD 2374649] := by
  unfold Nat.ModEq
  rw [split 2374649 1428148 1453148 1505510 (by norm_num) (by norm_num), piece36, split 2374649 1453148 1478148 1505510 (by norm_num) (by norm_num), piece37, split 2374649 1478148 1503148 1505510 (by norm_num) (by norm_num), piece38, piece39]

theorem piece40 : (∏ x ∈ Finset.Ico 1505510 1529072, x) % 2374649 = 1 := by
  rw [prod_mod 2374649 1505510 23562 1529072 rfl]; decide +kernel

theorem iv9 : (∏ x ∈ Finset.Ico 1505510 1529072, x) ≡ 1 [MOD 2374649] := by
  unfold Nat.ModEq
  rw [piece40]

theorem piece41 : (∏ x ∈ Finset.Ico 1529072 1554072, x) % 2374649 = 1452914 := by
  rw [prod_mod 2374649 1529072 25000 1554072 rfl]; decide +kernel

theorem piece42 : (∏ x ∈ Finset.Ico 1554072 1579072, x) % 2374649 = 617811 := by
  rw [prod_mod 2374649 1554072 25000 1579072 rfl]; decide +kernel

theorem piece43 : (∏ x ∈ Finset.Ico 1579072 1584716, x) % 2374649 = 614356 := by
  rw [prod_mod 2374649 1579072 5644 1584716 rfl]; decide +kernel

theorem iv10 : (∏ x ∈ Finset.Ico 1529072 1584716, x) ≡ 1 [MOD 2374649] := by
  unfold Nat.ModEq
  rw [split 2374649 1529072 1554072 1584716 (by norm_num) (by norm_num), piece41, split 2374649 1554072 1579072 1584716 (by norm_num) (by norm_num), piece42, piece43]

theorem piece44 : (∏ x ∈ Finset.Ico 1584716 1609716, x) % 2374649 = 342087 := by
  rw [prod_mod 2374649 1584716 25000 1609716 rfl]; decide +kernel

theorem piece45 : (∏ x ∈ Finset.Ico 1609716 1634716, x) % 2374649 = 1291750 := by
  rw [prod_mod 2374649 1609716 25000 1634716 rfl]; decide +kernel

theorem piece46 : (∏ x ∈ Finset.Ico 1634716 1659716, x) % 2374649 = 912067 := by
  rw [prod_mod 2374649 1634716 25000 1659716 rfl]; decide +kernel

theorem piece47 : (∏ x ∈ Finset.Ico 1659716 1684716, x) % 2374649 = 48249 := by
  rw [prod_mod 2374649 1659716 25000 1684716 rfl]; decide +kernel

theorem piece48 : (∏ x ∈ Finset.Ico 1684716 1684870, x) % 2374649 = 2226896 := by
  rw [prod_mod 2374649 1684716 154 1684870 rfl]; decide +kernel

theorem iv11 : (∏ x ∈ Finset.Ico 1584716 1684870, x) ≡ 1 [MOD 2374649] := by
  unfold Nat.ModEq
  rw [split 2374649 1584716 1609716 1684870 (by norm_num) (by norm_num), piece44, split 2374649 1609716 1634716 1684870 (by norm_num) (by norm_num), piece45, split 2374649 1634716 1659716 1684870 (by norm_num) (by norm_num), piece46, split 2374649 1659716 1684716 1684870 (by norm_num) (by norm_num), piece47, piece48]

theorem piece49 : (∏ x ∈ Finset.Ico 1684870 1709870, x) % 2374649 = 2013654 := by
  rw [prod_mod 2374649 1684870 25000 1709870 rfl]; decide +kernel

theorem piece50 : (∏ x ∈ Finset.Ico 1709870 1734870, x) % 2374649 = 495215 := by
  rw [prod_mod 2374649 1709870 25000 1734870 rfl]; decide +kernel

theorem piece51 : (∏ x ∈ Finset.Ico 1734870 1759870, x) % 2374649 = 47921 := by
  rw [prod_mod 2374649 1734870 25000 1759870 rfl]; decide +kernel

theorem piece52 : (∏ x ∈ Finset.Ico 1759870 1784870, x) % 2374649 = 777641 := by
  rw [prod_mod 2374649 1759870 25000 1784870 rfl]; decide +kernel

theorem piece53 : (∏ x ∈ Finset.Ico 1784870 1809870, x) % 2374649 = 861011 := by
  rw [prod_mod 2374649 1784870 25000 1809870 rfl]; decide +kernel

theorem piece54 : (∏ x ∈ Finset.Ico 1809870 1834870, x) % 2374649 = 1777138 := by
  rw [prod_mod 2374649 1809870 25000 1834870 rfl]; decide +kernel

theorem piece55 : (∏ x ∈ Finset.Ico 1834870 1859870, x) % 2374649 = 2285902 := by
  rw [prod_mod 2374649 1834870 25000 1859870 rfl]; decide +kernel

theorem piece56 : (∏ x ∈ Finset.Ico 1859870 1884870, x) % 2374649 = 1831800 := by
  rw [prod_mod 2374649 1859870 25000 1884870 rfl]; decide +kernel

theorem piece57 : (∏ x ∈ Finset.Ico 1884870 1909870, x) % 2374649 = 250112 := by
  rw [prod_mod 2374649 1884870 25000 1909870 rfl]; decide +kernel

theorem piece58 : (∏ x ∈ Finset.Ico 1909870 1934870, x) % 2374649 = 988179 := by
  rw [prod_mod 2374649 1909870 25000 1934870 rfl]; decide +kernel

theorem piece59 : (∏ x ∈ Finset.Ico 1934870 1959870, x) % 2374649 = 1260213 := by
  rw [prod_mod 2374649 1934870 25000 1959870 rfl]; decide +kernel

theorem piece60 : (∏ x ∈ Finset.Ico 1959870 1984870, x) % 2374649 = 2186724 := by
  rw [prod_mod 2374649 1959870 25000 1984870 rfl]; decide +kernel

theorem piece61 : (∏ x ∈ Finset.Ico 1984870 2009870, x) % 2374649 = 687499 := by
  rw [prod_mod 2374649 1984870 25000 2009870 rfl]; decide +kernel

theorem piece62 : (∏ x ∈ Finset.Ico 2009870 2034870, x) % 2374649 = 2323666 := by
  rw [prod_mod 2374649 2009870 25000 2034870 rfl]; decide +kernel

theorem piece63 : (∏ x ∈ Finset.Ico 2034870 2059870, x) % 2374649 = 1454783 := by
  rw [prod_mod 2374649 2034870 25000 2059870 rfl]; decide +kernel

theorem piece64 : (∏ x ∈ Finset.Ico 2059870 2084870, x) % 2374649 = 245950 := by
  rw [prod_mod 2374649 2059870 25000 2084870 rfl]; decide +kernel

theorem piece65 : (∏ x ∈ Finset.Ico 2084870 2109870, x) % 2374649 = 1934802 := by
  rw [prod_mod 2374649 2084870 25000 2109870 rfl]; decide +kernel

theorem piece66 : (∏ x ∈ Finset.Ico 2109870 2134870, x) % 2374649 = 2113713 := by
  rw [prod_mod 2374649 2109870 25000 2134870 rfl]; decide +kernel

theorem piece67 : (∏ x ∈ Finset.Ico 2134870 2159870, x) % 2374649 = 1445858 := by
  rw [prod_mod 2374649 2134870 25000 2159870 rfl]; decide +kernel

theorem piece68 : (∏ x ∈ Finset.Ico 2159870 2184870, x) % 2374649 = 785007 := by
  rw [prod_mod 2374649 2159870 25000 2184870 rfl]; decide +kernel

theorem piece69 : (∏ x ∈ Finset.Ico 2184870 2209870, x) % 2374649 = 1176869 := by
  rw [prod_mod 2374649 2184870 25000 2209870 rfl]; decide +kernel

theorem piece70 : (∏ x ∈ Finset.Ico 2209870 2234870, x) % 2374649 = 2235818 := by
  rw [prod_mod 2374649 2209870 25000 2234870 rfl]; decide +kernel

theorem piece71 : (∏ x ∈ Finset.Ico 2234870 2259870, x) % 2374649 = 78825 := by
  rw [prod_mod 2374649 2234870 25000 2259870 rfl]; decide +kernel

theorem piece72 : (∏ x ∈ Finset.Ico 2259870 2284870, x) % 2374649 = 1255446 := by
  rw [prod_mod 2374649 2259870 25000 2284870 rfl]; decide +kernel

theorem piece73 : (∏ x ∈ Finset.Ico 2284870 2309870, x) % 2374649 = 1966264 := by
  rw [prod_mod 2374649 2284870 25000 2309870 rfl]; decide +kernel

theorem piece74 : (∏ x ∈ Finset.Ico 2309870 2334870, x) % 2374649 = 1537644 := by
  rw [prod_mod 2374649 2309870 25000 2334870 rfl]; decide +kernel

theorem piece75 : (∏ x ∈ Finset.Ico 2334870 2359870, x) % 2374649 = 1447599 := by
  rw [prod_mod 2374649 2334870 25000 2359870 rfl]; decide +kernel

theorem piece76 : (∏ x ∈ Finset.Ico 2359870 2374649, x) % 2374649 = 664076 := by
  rw [prod_mod 2374649 2359870 14779 2374649 rfl]; decide +kernel

theorem iv12 : (∏ x ∈ Finset.Ico 1684870 2374649, x) ≡ 1 [MOD 2374649] := by
  unfold Nat.ModEq
  rw [split 2374649 1684870 1709870 2374649 (by norm_num) (by norm_num), piece49, split 2374649 1709870 1734870 2374649 (by norm_num) (by norm_num), piece50, split 2374649 1734870 1759870 2374649 (by norm_num) (by norm_num), piece51, split 2374649 1759870 1784870 2374649 (by norm_num) (by norm_num), piece52, split 2374649 1784870 1809870 2374649 (by norm_num) (by norm_num), piece53, split 2374649 1809870 1834870 2374649 (by norm_num) (by norm_num), piece54, split 2374649 1834870 1859870 2374649 (by norm_num) (by norm_num), piece55, split 2374649 1859870 1884870 2374649 (by norm_num) (by norm_num), piece56, split 2374649 1884870 1909870 2374649 (by norm_num) (by norm_num), piece57, split 2374649 1909870 1934870 2374649 (by norm_num) (by norm_num), piece58, split 2374649 1934870 1959870 2374649 (by norm_num) (by norm_num), piece59, split 2374649 1959870 1984870 2374649 (by norm_num) (by norm_num), piece60, split 2374649 1984870 2009870 2374649 (by norm_num) (by norm_num), piece61, split 2374649 2009870 2034870 2374649 (by norm_num) (by norm_num), piece62, split 2374649 2034870 2059870 2374649 (by norm_num) (by norm_num), piece63, split 2374649 2059870 2084870 2374649 (by norm_num) (by norm_num), piece64, split 2374649 2084870 2109870 2374649 (by norm_num) (by norm_num), piece65, split 2374649 2109870 2134870 2374649 (by norm_num) (by norm_num), piece66, split 2374649 2134870 2159870 2374649 (by norm_num) (by norm_num), piece67, split 2374649 2159870 2184870 2374649 (by norm_num) (by norm_num), piece68, split 2374649 2184870 2209870 2374649 (by norm_num) (by norm_num), piece69, split 2374649 2209870 2234870 2374649 (by norm_num) (by norm_num), piece70, split 2374649 2234870 2259870 2374649 (by norm_num) (by norm_num), piece71, split 2374649 2259870 2284870 2374649 (by norm_num) (by norm_num), piece72, split 2374649 2284870 2309870 2374649 (by norm_num) (by norm_num), piece73, split 2374649 2309870 2334870 2374649 (by norm_num) (by norm_num), piece74, split 2374649 2334870 2359870 2374649 (by norm_num) (by norm_num), piece75, piece76]



def B (j : ℕ) : ℕ := [653599, 689780, 789934, 845578, 869140, 946502, 950027, 1410795, 1428148, 1505510, 1529072, 1584716, 1684870, 2374649].getD j 0

lemma B_lt : ∀ j < 13, B j < B (j + 1) := by decide

lemma B_iv : ∀ j < 13, (∏ x ∈ Finset.Ico (B j) (B (j + 1)), x) ≡ 1 [MOD 2374649] := by
  intro j hj
  interval_cases j
  · exact iv0
  · exact iv1
  · exact iv2
  · exact iv3
  · exact iv4
  · exact iv5
  · exact iv6
  · exact iv7
  · exact iv8
  · exact iv9
  · exact iv10
  · exact iv11
  · exact iv12

end W13

open W13 in
theorem erdos_1056_up_to_thirteen :
    ∀ k : ℕ, 2 ≤ k → k ≤ 13 → ∃ (p : ℕ) (_ : p.Prime) (b : Fin (k + 1) → ℕ) (_ : StrictMono b),
      Erdos1056.AllModProdEqualsOne p b := by
  intro k hk2 hkK
  refine ⟨2374649, by norm_num, fun i => B i.val, ?_, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    simpa using B_lt i.val (by omega)
  · intro i
    have hv : ((i.castSucc + 1 : Fin (k + 1)) : ℕ) = i.val + 1 := by
      rw [Fin.val_add, Fin.val_castSucc, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [hv, Fin.val_castSucc]
    exact B_iv i.val (by omega)
