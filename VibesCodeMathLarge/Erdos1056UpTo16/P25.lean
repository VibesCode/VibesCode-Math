module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece100 : (∏ t ∈ Finset.Ico 78649243 79449243, t) % 169916011 = 83181161 := by
  rw [piece_eq 169916011 78649243 100000 0 79449243 rfl]; decide +kernel

theorem piece101 : (∏ t ∈ Finset.Ico 79449243 80249243, t) % 169916011 = 131525941 := by
  rw [piece_eq 169916011 79449243 100000 0 80249243 rfl]; decide +kernel

theorem piece102 : (∏ t ∈ Finset.Ico 80249243 81049243, t) % 169916011 = 42482571 := by
  rw [piece_eq 169916011 80249243 100000 0 81049243 rfl]; decide +kernel

theorem piece103 : (∏ t ∈ Finset.Ico 81049243 81849243, t) % 169916011 = 78729649 := by
  rw [piece_eq 169916011 81049243 100000 0 81849243 rfl]; decide +kernel

end W16
