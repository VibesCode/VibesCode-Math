module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece44 : (∏ t ∈ Finset.Ico 36012282 36812282, t) % 169916011 = 150862377 := by
  rw [piece_eq 169916011 36012282 100000 0 36812282 rfl]; decide +kernel

theorem piece45 : (∏ t ∈ Finset.Ico 36812282 37612282, t) % 169916011 = 146800975 := by
  rw [piece_eq 169916011 36812282 100000 0 37612282 rfl]; decide +kernel

theorem piece46 : (∏ t ∈ Finset.Ico 37612282 38412282, t) % 169916011 = 44497190 := by
  rw [piece_eq 169916011 37612282 100000 0 38412282 rfl]; decide +kernel

theorem piece47 : (∏ t ∈ Finset.Ico 38412282 39212282, t) % 169916011 = 98635809 := by
  rw [piece_eq 169916011 38412282 100000 0 39212282 rfl]; decide +kernel

end W16
