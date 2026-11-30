module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece36 : (∏ t ∈ Finset.Ico 29612282 30412282, t) % 169916011 = 154625973 := by
  rw [piece_eq 169916011 29612282 100000 0 30412282 rfl]; decide +kernel

theorem piece37 : (∏ t ∈ Finset.Ico 30412282 31212282, t) % 169916011 = 28629070 := by
  rw [piece_eq 169916011 30412282 100000 0 31212282 rfl]; decide +kernel

theorem piece38 : (∏ t ∈ Finset.Ico 31212282 32012282, t) % 169916011 = 159662965 := by
  rw [piece_eq 169916011 31212282 100000 0 32012282 rfl]; decide +kernel

theorem piece39 : (∏ t ∈ Finset.Ico 32012282 32812282, t) % 169916011 = 163328502 := by
  rw [piece_eq 169916011 32012282 100000 0 32812282 rfl]; decide +kernel

end W16
