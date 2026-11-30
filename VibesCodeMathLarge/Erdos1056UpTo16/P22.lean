module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece88 : (∏ t ∈ Finset.Ico 69049243 69849243, t) % 169916011 = 60390090 := by
  rw [piece_eq 169916011 69049243 100000 0 69849243 rfl]; decide +kernel

theorem piece89 : (∏ t ∈ Finset.Ico 69849243 70649243, t) % 169916011 = 66968718 := by
  rw [piece_eq 169916011 69849243 100000 0 70649243 rfl]; decide +kernel

theorem piece90 : (∏ t ∈ Finset.Ico 70649243 71449243, t) % 169916011 = 50214892 := by
  rw [piece_eq 169916011 70649243 100000 0 71449243 rfl]; decide +kernel

theorem piece91 : (∏ t ∈ Finset.Ico 71449243 72249243, t) % 169916011 = 27619948 := by
  rw [piece_eq 169916011 71449243 100000 0 72249243 rfl]; decide +kernel

end W16
