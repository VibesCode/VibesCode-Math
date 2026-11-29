module

public import FormalConjectures.ErdosProblems.«340»

@[expose] public section

/-! Challenge: the statement only. The proof is in `Solution.lean`. -/

/-!
Erdős Problem 340, the greedy Sidon sequence A = 1, 2, 4, 8, 13, 21, 31, … (OEIS A005282), as defined in
formal-conjectures (`Finset.greedySidon`, used by `Erdos340`).

The claim: (1) its first 128 terms (indices 0 to 127) are the listed numbers, and
(2) every integer d with 1 ≤ d ≤ 165, other than the 18 numbers listed, lies in the difference set A − A
(the listed numbers are the first 18 terms of OEIS A080200, conjectured never to be differences;
formal-conjectures `erdos_340.variants._22_mem_sub` is the case d = 22, and `_33_mem_sub` is open).
-/

open scoped Pointwise

theorem erdos_340_greedy_sidon_differences :
    (∀ n ≤ 127, Finset.greedySidon n = [1,2,4,8,13,21,31,45,66,81,97,123,148,182,204,252,290,361,401,475,565,593,662,775,822,916,970,1016,1159,1312,1395,1523,1572,1821,1896,2029,2254,2379,2510,2780,2925,3155,3354,3591,3797,3998,4297,4433,4779,4851,5123,5243,5298,5751,5998,6374,6801,6925,7460,7547,7789,8220,8503,8730,8942,9882,10200,10587,10898,11289,11614,11876,12034,12931,13394,14047,14534,14901,15166,15688,15972,16619,17355,17932,18845,19071,19631,19670,20722,21948,22526,23291,23564,23881,24596,24768,25631,26037,26255,27219,28566,29775,30094,31311,32217,32620,32912,34277,35330,35469,36204,38647,39160,39223,39943,40800,41882,42549,43394,44879,45907,47421,47512,48297,50064,50902,52703,52764].getD n 0) ∧
    (∀ d : ℕ, 1 ≤ d → d ≤ 165 → d ∉ ({33, 88, 98, 99, 105, 106, 112, 126, 130, 132, 134, 150, 152, 154, 156, 162, 163, 165} : Finset ℕ) →
      d ∈ Set.range Finset.greedySidon - Set.range Finset.greedySidon) := by
  sorry
