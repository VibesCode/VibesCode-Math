module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece84 : (∏ t ∈ Finset.Ico 65849243 66649243, t) % 169916011 = 80146628 := by
  rw [piece_eq 169916011 65849243 100000 0 66649243 rfl]; decide +kernel

theorem piece85 : (∏ t ∈ Finset.Ico 66649243 67449243, t) % 169916011 = 46794645 := by
  rw [piece_eq 169916011 66649243 100000 0 67449243 rfl]; decide +kernel

theorem piece86 : (∏ t ∈ Finset.Ico 67449243 68249243, t) % 169916011 = 104375448 := by
  rw [piece_eq 169916011 67449243 100000 0 68249243 rfl]; decide +kernel

theorem piece87 : (∏ t ∈ Finset.Ico 68249243 69049243, t) % 169916011 = 4869060 := by
  rw [piece_eq 169916011 68249243 100000 0 69049243 rfl]; decide +kernel

end W16
