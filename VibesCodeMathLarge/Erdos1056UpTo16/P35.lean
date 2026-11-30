module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece140 : (∏ t ∈ Finset.Ico 109653378 110453378, t) % 169916011 = 22264494 := by
  rw [piece_eq 169916011 109653378 100000 0 110453378 rfl]; decide +kernel

theorem piece141 : (∏ t ∈ Finset.Ico 110453378 111253378, t) % 169916011 = 12025414 := by
  rw [piece_eq 169916011 110453378 100000 0 111253378 rfl]; decide +kernel

theorem piece142 : (∏ t ∈ Finset.Ico 111253378 111309734, t) % 169916011 = 1679677 := by
  rw [piece_eq 169916011 111253378 7044 4 111309734 rfl]; decide +kernel

theorem piece143 : (∏ t ∈ Finset.Ico 111309734 112109734, t) % 169916011 = 102488930 := by
  rw [piece_eq 169916011 111309734 100000 0 112109734 rfl]; decide +kernel

end W16
