module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece48 : (∏ t ∈ Finset.Ico 39212282 40012282, t) % 169916011 = 79769804 := by
  rw [piece_eq 169916011 39212282 100000 0 40012282 rfl]; decide +kernel

theorem piece49 : (∏ t ∈ Finset.Ico 40012282 40812282, t) % 169916011 = 74797193 := by
  rw [piece_eq 169916011 40012282 100000 0 40812282 rfl]; decide +kernel

theorem piece50 : (∏ t ∈ Finset.Ico 40812282 41612282, t) % 169916011 = 100038884 := by
  rw [piece_eq 169916011 40812282 100000 0 41612282 rfl]; decide +kernel

theorem piece51 : (∏ t ∈ Finset.Ico 41612282 42412282, t) % 169916011 = 133198431 := by
  rw [piece_eq 169916011 41612282 100000 0 42412282 rfl]; decide +kernel

end W16
