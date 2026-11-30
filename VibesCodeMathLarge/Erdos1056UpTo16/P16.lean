module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece64 : (∏ t ∈ Finset.Ico 50789288 51589288, t) % 169916011 = 16794248 := by
  rw [piece_eq 169916011 50789288 100000 0 51589288 rfl]; decide +kernel

theorem piece65 : (∏ t ∈ Finset.Ico 51589288 52389288, t) % 169916011 = 150296222 := by
  rw [piece_eq 169916011 51589288 100000 0 52389288 rfl]; decide +kernel

theorem piece66 : (∏ t ∈ Finset.Ico 52389288 53189288, t) % 169916011 = 23457771 := by
  rw [piece_eq 169916011 52389288 100000 0 53189288 rfl]; decide +kernel

theorem piece67 : (∏ t ∈ Finset.Ico 53189288 53989288, t) % 169916011 = 44998976 := by
  rw [piece_eq 169916011 53189288 100000 0 53989288 rfl]; decide +kernel

end W16
