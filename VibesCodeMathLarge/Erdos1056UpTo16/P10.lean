module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece40 : (∏ t ∈ Finset.Ico 32812282 33612282, t) % 169916011 = 50871774 := by
  rw [piece_eq 169916011 32812282 100000 0 33612282 rfl]; decide +kernel

theorem piece41 : (∏ t ∈ Finset.Ico 33612282 34412282, t) % 169916011 = 47403335 := by
  rw [piece_eq 169916011 33612282 100000 0 34412282 rfl]; decide +kernel

theorem piece42 : (∏ t ∈ Finset.Ico 34412282 35212282, t) % 169916011 = 14482320 := by
  rw [piece_eq 169916011 34412282 100000 0 35212282 rfl]; decide +kernel

theorem piece43 : (∏ t ∈ Finset.Ico 35212282 36012282, t) % 169916011 = 90643132 := by
  rw [piece_eq 169916011 35212282 100000 0 36012282 rfl]; decide +kernel

end W16
