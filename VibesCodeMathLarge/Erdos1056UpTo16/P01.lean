module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece4 : (∏ t ∈ Finset.Ico 4509628 5309628, t) % 169916011 = 127112595 := by
  rw [piece_eq 169916011 4509628 100000 0 5309628 rfl]; decide +kernel

theorem piece5 : (∏ t ∈ Finset.Ico 5309628 6109628, t) % 169916011 = 58685337 := by
  rw [piece_eq 169916011 5309628 100000 0 6109628 rfl]; decide +kernel

theorem piece6 : (∏ t ∈ Finset.Ico 6109628 6909628, t) % 169916011 = 76965993 := by
  rw [piece_eq 169916011 6109628 100000 0 6909628 rfl]; decide +kernel

theorem piece7 : (∏ t ∈ Finset.Ico 6909628 7709628, t) % 169916011 = 46808073 := by
  rw [piece_eq 169916011 6909628 100000 0 7709628 rfl]; decide +kernel

end W16
