module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece176 : (∏ t ∈ Finset.Ico 137098422 137898422, t) % 169916011 = 148836118 := by
  rw [piece_eq 169916011 137098422 100000 0 137898422 rfl]; decide +kernel

theorem piece177 : (∏ t ∈ Finset.Ico 137898422 138698422, t) % 169916011 = 82592070 := by
  rw [piece_eq 169916011 137898422 100000 0 138698422 rfl]; decide +kernel

theorem piece178 : (∏ t ∈ Finset.Ico 138698422 139498422, t) % 169916011 = 153507092 := by
  rw [piece_eq 169916011 138698422 100000 0 139498422 rfl]; decide +kernel

theorem piece179 : (∏ t ∈ Finset.Ico 139498422 140298422, t) % 169916011 = 43936386 := by
  rw [piece_eq 169916011 139498422 100000 0 140298422 rfl]; decide +kernel

end W16
