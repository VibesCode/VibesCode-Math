module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece24 : (∏ t ∈ Finset.Ico 20012282 20812282, t) % 169916011 = 95599355 := by
  rw [piece_eq 169916011 20012282 100000 0 20812282 rfl]; decide +kernel

theorem piece25 : (∏ t ∈ Finset.Ico 20812282 21612282, t) % 169916011 = 161055252 := by
  rw [piece_eq 169916011 20812282 100000 0 21612282 rfl]; decide +kernel

theorem piece26 : (∏ t ∈ Finset.Ico 21612282 22412282, t) % 169916011 = 32600414 := by
  rw [piece_eq 169916011 21612282 100000 0 22412282 rfl]; decide +kernel

theorem piece27 : (∏ t ∈ Finset.Ico 22412282 23212282, t) % 169916011 = 47347691 := by
  rw [piece_eq 169916011 22412282 100000 0 23212282 rfl]; decide +kernel

end W16
