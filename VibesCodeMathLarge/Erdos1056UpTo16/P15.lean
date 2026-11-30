module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece60 : (∏ t ∈ Finset.Ico 47589288 48389288, t) % 169916011 = 162856713 := by
  rw [piece_eq 169916011 47589288 100000 0 48389288 rfl]; decide +kernel

theorem piece61 : (∏ t ∈ Finset.Ico 48389288 49189288, t) % 169916011 = 169699430 := by
  rw [piece_eq 169916011 48389288 100000 0 49189288 rfl]; decide +kernel

theorem piece62 : (∏ t ∈ Finset.Ico 49189288 49989288, t) % 169916011 = 1010907 := by
  rw [piece_eq 169916011 49189288 100000 0 49989288 rfl]; decide +kernel

theorem piece63 : (∏ t ∈ Finset.Ico 49989288 50789288, t) % 169916011 = 102656047 := by
  rw [piece_eq 169916011 49989288 100000 0 50789288 rfl]; decide +kernel

end W16
