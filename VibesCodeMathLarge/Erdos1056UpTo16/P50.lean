module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece200 : (∏ t ∈ Finset.Ico 154927984 155727984, t) % 169916011 = 81844450 := by
  rw [piece_eq 169916011 154927984 100000 0 155727984 rfl]; decide +kernel

theorem piece201 : (∏ t ∈ Finset.Ico 155727984 156527984, t) % 169916011 = 145188494 := by
  rw [piece_eq 169916011 155727984 100000 0 156527984 rfl]; decide +kernel

theorem piece202 : (∏ t ∈ Finset.Ico 156527984 157327984, t) % 169916011 = 110290630 := by
  rw [piece_eq 169916011 156527984 100000 0 157327984 rfl]; decide +kernel

theorem piece203 : (∏ t ∈ Finset.Ico 157327984 157387060, t) % 169916011 = 78355827 := by
  rw [piece_eq 169916011 157327984 7384 4 157387060 rfl]; decide +kernel

end W16
