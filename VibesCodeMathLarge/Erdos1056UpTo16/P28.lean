module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece112 : (∏ t ∈ Finset.Ico 87643188 88443188, t) % 169916011 = 5403430 := by
  rw [piece_eq 169916011 87643188 100000 0 88443188 rfl]; decide +kernel

theorem piece113 : (∏ t ∈ Finset.Ico 88443188 89243188, t) % 169916011 = 161205445 := by
  rw [piece_eq 169916011 88443188 100000 0 89243188 rfl]; decide +kernel

theorem piece114 : (∏ t ∈ Finset.Ico 89243188 90043188, t) % 169916011 = 8731621 := by
  rw [piece_eq 169916011 89243188 100000 0 90043188 rfl]; decide +kernel

theorem piece115 : (∏ t ∈ Finset.Ico 90043188 90843188, t) % 169916011 = 123930551 := by
  rw [piece_eq 169916011 90043188 100000 0 90843188 rfl]; decide +kernel

end W16
