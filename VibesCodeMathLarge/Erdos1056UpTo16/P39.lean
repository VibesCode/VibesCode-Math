module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece156 : (∏ t ∈ Finset.Ico 121283196 122083196, t) % 169916011 = 71241226 := by
  rw [piece_eq 169916011 121283196 100000 0 122083196 rfl]; decide +kernel

theorem piece157 : (∏ t ∈ Finset.Ico 122083196 122883196, t) % 169916011 = 37044753 := by
  rw [piece_eq 169916011 122083196 100000 0 122883196 rfl]; decide +kernel

theorem piece158 : (∏ t ∈ Finset.Ico 122883196 123683196, t) % 169916011 = 135397984 := by
  rw [piece_eq 169916011 122883196 100000 0 123683196 rfl]; decide +kernel

theorem piece159 : (∏ t ∈ Finset.Ico 123683196 124483196, t) % 169916011 = 110886876 := by
  rw [piece_eq 169916011 123683196 100000 0 124483196 rfl]; decide +kernel

end W16
