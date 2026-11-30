module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece8 : (∏ t ∈ Finset.Ico 7709628 8509628, t) % 169916011 = 90009752 := by
  rw [piece_eq 169916011 7709628 100000 0 8509628 rfl]; decide +kernel

theorem piece9 : (∏ t ∈ Finset.Ico 8509628 9309628, t) % 169916011 = 47953222 := by
  rw [piece_eq 169916011 8509628 100000 0 9309628 rfl]; decide +kernel

theorem piece10 : (∏ t ∈ Finset.Ico 9309628 10109628, t) % 169916011 = 14564878 := by
  rw [piece_eq 169916011 9309628 100000 0 10109628 rfl]; decide +kernel

theorem piece11 : (∏ t ∈ Finset.Ico 10109628 10909628, t) % 169916011 = 62488988 := by
  rw [piece_eq 169916011 10109628 100000 0 10909628 rfl]; decide +kernel

end W16
