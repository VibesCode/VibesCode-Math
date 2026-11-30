module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece12 : (∏ t ∈ Finset.Ico 10909628 11709628, t) % 169916011 = 62772845 := by
  rw [piece_eq 169916011 10909628 100000 0 11709628 rfl]; decide +kernel

theorem piece13 : (∏ t ∈ Finset.Ico 11709628 12509628, t) % 169916011 = 148024084 := by
  rw [piece_eq 169916011 11709628 100000 0 12509628 rfl]; decide +kernel

theorem piece14 : (∏ t ∈ Finset.Ico 12509628 13309628, t) % 169916011 = 84572492 := by
  rw [piece_eq 169916011 12509628 100000 0 13309628 rfl]; decide +kernel

theorem piece15 : (∏ t ∈ Finset.Ico 13309628 14109628, t) % 169916011 = 122397074 := by
  rw [piece_eq 169916011 13309628 100000 0 14109628 rfl]; decide +kernel

end W16
