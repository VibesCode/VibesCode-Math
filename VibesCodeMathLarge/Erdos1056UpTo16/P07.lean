module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece28 : (∏ t ∈ Finset.Ico 23212282 24012282, t) % 169916011 = 134948872 := by
  rw [piece_eq 169916011 23212282 100000 0 24012282 rfl]; decide +kernel

theorem piece29 : (∏ t ∈ Finset.Ico 24012282 24812282, t) % 169916011 = 124810394 := by
  rw [piece_eq 169916011 24012282 100000 0 24812282 rfl]; decide +kernel

theorem piece30 : (∏ t ∈ Finset.Ico 24812282 25612282, t) % 169916011 = 103732477 := by
  rw [piece_eq 169916011 24812282 100000 0 25612282 rfl]; decide +kernel

theorem piece31 : (∏ t ∈ Finset.Ico 25612282 26412282, t) % 169916011 = 141731149 := by
  rw [piece_eq 169916011 25612282 100000 0 26412282 rfl]; decide +kernel

end W16
