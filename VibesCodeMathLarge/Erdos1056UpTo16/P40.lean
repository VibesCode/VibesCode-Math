module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece160 : (∏ t ∈ Finset.Ico 124483196 125283196, t) % 169916011 = 117314749 := by
  rw [piece_eq 169916011 124483196 100000 0 125283196 rfl]; decide +kernel

theorem piece161 : (∏ t ∈ Finset.Ico 125283196 126083196, t) % 169916011 = 124349624 := by
  rw [piece_eq 169916011 125283196 100000 0 126083196 rfl]; decide +kernel

theorem piece162 : (∏ t ∈ Finset.Ico 126083196 126883196, t) % 169916011 = 97759561 := by
  rw [piece_eq 169916011 126083196 100000 0 126883196 rfl]; decide +kernel

theorem piece163 : (∏ t ∈ Finset.Ico 126883196 127683196, t) % 169916011 = 62906170 := by
  rw [piece_eq 169916011 126883196 100000 0 127683196 rfl]; decide +kernel

end W16
