module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece108 : (∏ t ∈ Finset.Ico 85049243 85849243, t) % 169916011 = 101435279 := by
  rw [piece_eq 169916011 85049243 100000 0 85849243 rfl]; decide +kernel

theorem piece109 : (∏ t ∈ Finset.Ico 85849243 86649243, t) % 169916011 = 120624328 := by
  rw [piece_eq 169916011 85849243 100000 0 86649243 rfl]; decide +kernel

theorem piece110 : (∏ t ∈ Finset.Ico 86649243 86843188, t) % 169916011 = 73140478 := by
  rw [piece_eq 169916011 86649243 24243 1 86843188 rfl]; decide +kernel

theorem piece111 : (∏ t ∈ Finset.Ico 86843188 87643188, t) % 169916011 = 54858353 := by
  rw [piece_eq 169916011 86843188 100000 0 87643188 rfl]; decide +kernel

end W16
