module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece104 : (∏ t ∈ Finset.Ico 81849243 82649243, t) % 169916011 = 78523526 := by
  rw [piece_eq 169916011 81849243 100000 0 82649243 rfl]; decide +kernel

theorem piece105 : (∏ t ∈ Finset.Ico 82649243 83449243, t) % 169916011 = 66671696 := by
  rw [piece_eq 169916011 82649243 100000 0 83449243 rfl]; decide +kernel

theorem piece106 : (∏ t ∈ Finset.Ico 83449243 84249243, t) % 169916011 = 156864945 := by
  rw [piece_eq 169916011 83449243 100000 0 84249243 rfl]; decide +kernel

theorem piece107 : (∏ t ∈ Finset.Ico 84249243 85049243, t) % 169916011 = 166756735 := by
  rw [piece_eq 169916011 84249243 100000 0 85049243 rfl]; decide +kernel

end W16
