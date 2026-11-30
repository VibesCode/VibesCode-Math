module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece180 : (∏ t ∈ Finset.Ico 140298422 141098422, t) % 169916011 = 116958835 := by
  rw [piece_eq 169916011 140298422 100000 0 141098422 rfl]; decide +kernel

theorem piece181 : (∏ t ∈ Finset.Ico 141098422 141898422, t) % 169916011 = 101791750 := by
  rw [piece_eq 169916011 141098422 100000 0 141898422 rfl]; decide +kernel

theorem piece182 : (∏ t ∈ Finset.Ico 141898422 142698422, t) % 169916011 = 81164663 := by
  rw [piece_eq 169916011 141898422 100000 0 142698422 rfl]; decide +kernel

theorem piece183 : (∏ t ∈ Finset.Ico 142698422 143498422, t) % 169916011 = 81514276 := by
  rw [piece_eq 169916011 142698422 100000 0 143498422 rfl]; decide +kernel

end W16
