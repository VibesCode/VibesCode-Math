module

public import VibesCodeMath.Erdos340GreedySidon.Solution

@[expose] public section

/-! Restates the claim of `Challenge.lean` word for word and checks that `Solution.lean` proves it,
using only the standard axioms (propext, Classical.choice, Quot.sound). It also checks that a second,
separately written version of the statement is equivalent to ours. -/

open scoped Pointwise

theorem erdos340_greedy_sidon_check :
    (∀ n ≤ 127, Finset.greedySidon n = [1,2,4,8,13,21,31,45,66,81,97,123,148,182,204,252,290,361,401,475,565,593,662,775,822,916,970,1016,1159,1312,1395,1523,1572,1821,1896,2029,2254,2379,2510,2780,2925,3155,3354,3591,3797,3998,4297,4433,4779,4851,5123,5243,5298,5751,5998,6374,6801,6925,7460,7547,7789,8220,8503,8730,8942,9882,10200,10587,10898,11289,11614,11876,12034,12931,13394,14047,14534,14901,15166,15688,15972,16619,17355,17932,18845,19071,19631,19670,20722,21948,22526,23291,23564,23881,24596,24768,25631,26037,26255,27219,28566,29775,30094,31311,32217,32620,32912,34277,35330,35469,36204,38647,39160,39223,39943,40800,41882,42549,43394,44879,45907,47421,47512,48297,50064,50902,52703,52764].getD n 0) ∧
    (∀ d : ℕ, 1 ≤ d → d ≤ 165 → d ∉ ({33, 88, 98, 99, 105, 106, 112, 126, 130, 132, 134, 150, 152, 154, 156, 162, 163, 165} : Finset ℕ) →
      d ∈ Set.range Finset.greedySidon - Set.range Finset.greedySidon) :=
  erdos_340_greedy_sidon_differences

#print axioms erdos340_greedy_sidon_check

namespace Erdos340GreedySidon

def second_translation : Prop :=
  (∀ i : ℕ, i < 128 →
      Finset.greedySidon i = ([1,2,4,8,13,21,31,45,66,81,97,123,148,182,204,252,290,361,401,475,565,593,662,775,822,916,970,1016,1159,1312,1395,1523,1572,1821,1896,2029,2254,2379,2510,2780,2925,3155,3354,3591,3797,3998,4297,4433,4779,4851,5123,5243,5298,5751,5998,6374,6801,6925,7460,7547,7789,8220,8503,8730,8942,9882,10200,10587,10898,11289,11614,11876,12034,12931,13394,14047,14534,14901,15166,15688,15972,16619,17355,17932,18845,19071,19631,19670,20722,21948,22526,23291,23564,23881,24596,24768,25631,26037,26255,27219,28566,29775,30094,31311,32217,32620,32912,34277,35330,35469,36204,38647,39160,39223,39943,40800,41882,42549,43394,44879,45907,47421,47512,48297,50064,50902,52703,52764] : List ℕ).getD i 0) ∧
  (∀ d : ℕ, 1 ≤ d → d ≤ 165 →
      d ∉ ({33, 88, 98, 99, 105, 106, 112, 126, 130, 132, 134, 150, 152, 154, 156, 162, 163, 165} : Finset ℕ) →
      ∃ i j : ℕ, Finset.greedySidon i = Finset.greedySidon j + d)

open scoped Pointwise

theorem equivalence : type_of% @erdos_340_greedy_sidon_differences ↔ second_translation := by
  unfold second_translation
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => h1 i (by omega), fun d hd1 hd2 hd => ?_⟩
    obtain ⟨x, ⟨i, rfl⟩, y, ⟨j, rfl⟩, e⟩ := h2 d hd1 hd2 hd
    exact ⟨i, j, by simp only at e; omega⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun n hn => h1 n (by omega), fun d hd1 hd2 hd => ?_⟩
    obtain ⟨i, j, e⟩ := h2 d hd1 hd2 hd
    exact ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, by simp only; omega⟩

theorem second_translation_holds : second_translation := equivalence.mp erdos_340_greedy_sidon_differences

end Erdos340GreedySidon

#print axioms Erdos340GreedySidon.second_translation_holds
