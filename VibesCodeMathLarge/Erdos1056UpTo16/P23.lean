module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece92 : (∏ t ∈ Finset.Ico 72249243 73049243, t) % 169916011 = 56390178 := by
  rw [piece_eq 169916011 72249243 100000 0 73049243 rfl]; decide +kernel

theorem piece93 : (∏ t ∈ Finset.Ico 73049243 73849243, t) % 169916011 = 8073516 := by
  rw [piece_eq 169916011 73049243 100000 0 73849243 rfl]; decide +kernel

theorem piece94 : (∏ t ∈ Finset.Ico 73849243 74649243, t) % 169916011 = 126632775 := by
  rw [piece_eq 169916011 73849243 100000 0 74649243 rfl]; decide +kernel

theorem piece95 : (∏ t ∈ Finset.Ico 74649243 75449243, t) % 169916011 = 15809515 := by
  rw [piece_eq 169916011 74649243 100000 0 75449243 rfl]; decide +kernel

end W16
