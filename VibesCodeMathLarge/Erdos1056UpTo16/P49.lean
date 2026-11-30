module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece196 : (∏ t ∈ Finset.Ico 151727984 152527984, t) % 169916011 = 4849371 := by
  rw [piece_eq 169916011 151727984 100000 0 152527984 rfl]; decide +kernel

theorem piece197 : (∏ t ∈ Finset.Ico 152527984 153327984, t) % 169916011 = 72948046 := by
  rw [piece_eq 169916011 152527984 100000 0 153327984 rfl]; decide +kernel

theorem piece198 : (∏ t ∈ Finset.Ico 153327984 154127984, t) % 169916011 = 112117901 := by
  rw [piece_eq 169916011 153327984 100000 0 154127984 rfl]; decide +kernel

theorem piece199 : (∏ t ∈ Finset.Ico 154127984 154927984, t) % 169916011 = 3565713 := by
  rw [piece_eq 169916011 154127984 100000 0 154927984 rfl]; decide +kernel

end W16
