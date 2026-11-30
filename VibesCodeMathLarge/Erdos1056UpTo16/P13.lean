module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece52 : (∏ t ∈ Finset.Ico 42412282 43212282, t) % 169916011 = 123219936 := by
  rw [piece_eq 169916011 42412282 100000 0 43212282 rfl]; decide +kernel

theorem piece53 : (∏ t ∈ Finset.Ico 43212282 44012282, t) % 169916011 = 125265297 := by
  rw [piece_eq 169916011 43212282 100000 0 44012282 rfl]; decide +kernel

theorem piece54 : (∏ t ∈ Finset.Ico 44012282 44736403, t) % 169916011 = 12226014 := by
  rw [piece_eq 169916011 44012282 90515 1 44736403 rfl]; decide +kernel

theorem piece55 : (∏ t ∈ Finset.Ico 44736403 44831452, t) % 169916011 = 1 := by
  rw [piece_eq 169916011 44736403 11881 1 44831452 rfl]; decide +kernel

end W16
