module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece68 : (∏ t ∈ Finset.Ico 53989288 54789288, t) % 169916011 = 14117804 := by
  rw [piece_eq 169916011 53989288 100000 0 54789288 rfl]; decide +kernel

theorem piece69 : (∏ t ∈ Finset.Ico 54789288 55589288, t) % 169916011 = 46273958 := by
  rw [piece_eq 169916011 54789288 100000 0 55589288 rfl]; decide +kernel

theorem piece70 : (∏ t ∈ Finset.Ico 55589288 56389288, t) % 169916011 = 527829 := by
  rw [piece_eq 169916011 55589288 100000 0 56389288 rfl]; decide +kernel

theorem piece71 : (∏ t ∈ Finset.Ico 56389288 57189288, t) % 169916011 = 150847916 := by
  rw [piece_eq 169916011 56389288 100000 0 57189288 rfl]; decide +kernel

end W16
