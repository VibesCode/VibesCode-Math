module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece124 : (∏ t ∈ Finset.Ico 97243188 98043188, t) % 169916011 = 47803985 := by
  rw [piece_eq 169916011 97243188 100000 0 98043188 rfl]; decide +kernel

theorem piece125 : (∏ t ∈ Finset.Ico 98043188 98843188, t) % 169916011 = 134711482 := by
  rw [piece_eq 169916011 98043188 100000 0 98843188 rfl]; decide +kernel

theorem piece126 : (∏ t ∈ Finset.Ico 98843188 99643188, t) % 169916011 = 6200860 := by
  rw [piece_eq 169916011 98843188 100000 0 99643188 rfl]; decide +kernel

theorem piece127 : (∏ t ∈ Finset.Ico 99643188 100443188, t) % 169916011 = 38826708 := by
  rw [piece_eq 169916011 99643188 100000 0 100443188 rfl]; decide +kernel

end W16
