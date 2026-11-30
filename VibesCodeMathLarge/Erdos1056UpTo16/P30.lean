module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece120 : (∏ t ∈ Finset.Ico 94043188 94843188, t) % 169916011 = 150994969 := by
  rw [piece_eq 169916011 94043188 100000 0 94843188 rfl]; decide +kernel

theorem piece121 : (∏ t ∈ Finset.Ico 94843188 95643188, t) % 169916011 = 89633554 := by
  rw [piece_eq 169916011 94843188 100000 0 95643188 rfl]; decide +kernel

theorem piece122 : (∏ t ∈ Finset.Ico 95643188 96443188, t) % 169916011 = 111437306 := by
  rw [piece_eq 169916011 95643188 100000 0 96443188 rfl]; decide +kernel

theorem piece123 : (∏ t ∈ Finset.Ico 96443188 97243188, t) % 169916011 = 47160024 := by
  rw [piece_eq 169916011 96443188 100000 0 97243188 rfl]; decide +kernel

end W16
