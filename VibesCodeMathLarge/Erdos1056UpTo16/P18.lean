module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece72 : (∏ t ∈ Finset.Ico 57189288 57243055, t) % 169916011 = 68838834 := by
  rw [piece_eq 169916011 57189288 6720 7 57243055 rfl]; decide +kernel

theorem piece73 : (∏ t ∈ Finset.Ico 57243055 58043055, t) % 169916011 = 84944640 := by
  rw [piece_eq 169916011 57243055 100000 0 58043055 rfl]; decide +kernel

theorem piece74 : (∏ t ∈ Finset.Ico 58043055 58843055, t) % 169916011 = 131649130 := by
  rw [piece_eq 169916011 58043055 100000 0 58843055 rfl]; decide +kernel

theorem piece75 : (∏ t ∈ Finset.Ico 58843055 59449243, t) % 169916011 = 18105861 := by
  rw [piece_eq 169916011 58843055 75773 4 59449243 rfl]; decide +kernel

end W16
