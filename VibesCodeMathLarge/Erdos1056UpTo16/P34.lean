module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece136 : (∏ t ∈ Finset.Ico 106843188 107643188, t) % 169916011 = 120448464 := by
  rw [piece_eq 169916011 106843188 100000 0 107643188 rfl]; decide +kernel

theorem piece137 : (∏ t ∈ Finset.Ico 107643188 108076991, t) % 169916011 = 65543975 := by
  rw [piece_eq 169916011 107643188 54225 3 108076991 rfl]; decide +kernel

theorem piece138 : (∏ t ∈ Finset.Ico 108076991 108853378, t) % 169916011 = 1 := by
  rw [piece_eq 169916011 108076991 97048 3 108853378 rfl]; decide +kernel

theorem piece139 : (∏ t ∈ Finset.Ico 108853378 109653378, t) % 169916011 = 75296590 := by
  rw [piece_eq 169916011 108853378 100000 0 109653378 rfl]; decide +kernel

end W16
