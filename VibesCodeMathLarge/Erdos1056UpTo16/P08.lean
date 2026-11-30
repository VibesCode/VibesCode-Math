module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece32 : (∏ t ∈ Finset.Ico 26412282 27212282, t) % 169916011 = 57311291 := by
  rw [piece_eq 169916011 26412282 100000 0 27212282 rfl]; decide +kernel

theorem piece33 : (∏ t ∈ Finset.Ico 27212282 28012282, t) % 169916011 = 8916379 := by
  rw [piece_eq 169916011 27212282 100000 0 28012282 rfl]; decide +kernel

theorem piece34 : (∏ t ∈ Finset.Ico 28012282 28812282, t) % 169916011 = 148187083 := by
  rw [piece_eq 169916011 28012282 100000 0 28812282 rfl]; decide +kernel

theorem piece35 : (∏ t ∈ Finset.Ico 28812282 29612282, t) % 169916011 = 169731582 := by
  rw [piece_eq 169916011 28812282 100000 0 29612282 rfl]; decide +kernel

end W16
