module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece0 : (∏ t ∈ Finset.Ico 1309628 2109628, t) % 169916011 = 115420707 := by
  rw [piece_eq 169916011 1309628 100000 0 2109628 rfl]; decide +kernel

theorem piece1 : (∏ t ∈ Finset.Ico 2109628 2909628, t) % 169916011 = 62764798 := by
  rw [piece_eq 169916011 2109628 100000 0 2909628 rfl]; decide +kernel

theorem piece2 : (∏ t ∈ Finset.Ico 2909628 3709628, t) % 169916011 = 26643492 := by
  rw [piece_eq 169916011 2909628 100000 0 3709628 rfl]; decide +kernel

theorem piece3 : (∏ t ∈ Finset.Ico 3709628 4509628, t) % 169916011 = 158482659 := by
  rw [piece_eq 169916011 3709628 100000 0 4509628 rfl]; decide +kernel

end W16
