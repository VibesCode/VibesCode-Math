module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece128 : (∏ t ∈ Finset.Ico 100443188 101243188, t) % 169916011 = 103767807 := by
  rw [piece_eq 169916011 100443188 100000 0 101243188 rfl]; decide +kernel

theorem piece129 : (∏ t ∈ Finset.Ico 101243188 102043188, t) % 169916011 = 74813098 := by
  rw [piece_eq 169916011 101243188 100000 0 102043188 rfl]; decide +kernel

theorem piece130 : (∏ t ∈ Finset.Ico 102043188 102843188, t) % 169916011 = 38370668 := by
  rw [piece_eq 169916011 102043188 100000 0 102843188 rfl]; decide +kernel

theorem piece131 : (∏ t ∈ Finset.Ico 102843188 103643188, t) % 169916011 = 133606030 := by
  rw [piece_eq 169916011 102843188 100000 0 103643188 rfl]; decide +kernel

end W16
