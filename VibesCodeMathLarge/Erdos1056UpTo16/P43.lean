module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece172 : (∏ t ∈ Finset.Ico 133898422 134698422, t) % 169916011 = 25729002 := by
  rw [piece_eq 169916011 133898422 100000 0 134698422 rfl]; decide +kernel

theorem piece173 : (∏ t ∈ Finset.Ico 134698422 135498422, t) % 169916011 = 129258556 := by
  rw [piece_eq 169916011 134698422 100000 0 135498422 rfl]; decide +kernel

theorem piece174 : (∏ t ∈ Finset.Ico 135498422 136298422, t) % 169916011 = 124261732 := by
  rw [piece_eq 169916011 135498422 100000 0 136298422 rfl]; decide +kernel

theorem piece175 : (∏ t ∈ Finset.Ico 136298422 137098422, t) % 169916011 = 92627556 := by
  rw [piece_eq 169916011 136298422 100000 0 137098422 rfl]; decide +kernel

end W16
