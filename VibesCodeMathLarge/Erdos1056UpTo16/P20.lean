module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece80 : (∏ t ∈ Finset.Ico 62649243 63449243, t) % 169916011 = 137865193 := by
  rw [piece_eq 169916011 62649243 100000 0 63449243 rfl]; decide +kernel

theorem piece81 : (∏ t ∈ Finset.Ico 63449243 64249243, t) % 169916011 = 45806102 := by
  rw [piece_eq 169916011 63449243 100000 0 64249243 rfl]; decide +kernel

theorem piece82 : (∏ t ∈ Finset.Ico 64249243 65049243, t) % 169916011 = 16391124 := by
  rw [piece_eq 169916011 64249243 100000 0 65049243 rfl]; decide +kernel

theorem piece83 : (∏ t ∈ Finset.Ico 65049243 65849243, t) % 169916011 = 87074012 := by
  rw [piece_eq 169916011 65049243 100000 0 65849243 rfl]; decide +kernel

end W16
