module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece20 : (∏ t ∈ Finset.Ico 17309628 18109628, t) % 169916011 = 35457085 := by
  rw [piece_eq 169916011 17309628 100000 0 18109628 rfl]; decide +kernel

theorem piece21 : (∏ t ∈ Finset.Ico 18109628 18412282, t) % 169916011 = 38988442 := by
  rw [piece_eq 169916011 18109628 37831 6 18412282 rfl]; decide +kernel

theorem piece22 : (∏ t ∈ Finset.Ico 18412282 19212282, t) % 169916011 = 131972163 := by
  rw [piece_eq 169916011 18412282 100000 0 19212282 rfl]; decide +kernel

theorem piece23 : (∏ t ∈ Finset.Ico 19212282 20012282, t) % 169916011 = 91792272 := by
  rw [piece_eq 169916011 19212282 100000 0 20012282 rfl]; decide +kernel

end W16
