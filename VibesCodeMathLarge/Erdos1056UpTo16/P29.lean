module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece116 : (∏ t ∈ Finset.Ico 90843188 91643188, t) % 169916011 = 116231083 := by
  rw [piece_eq 169916011 90843188 100000 0 91643188 rfl]; decide +kernel

theorem piece117 : (∏ t ∈ Finset.Ico 91643188 92443188, t) % 169916011 = 6948309 := by
  rw [piece_eq 169916011 91643188 100000 0 92443188 rfl]; decide +kernel

theorem piece118 : (∏ t ∈ Finset.Ico 92443188 93243188, t) % 169916011 = 122642249 := by
  rw [piece_eq 169916011 92443188 100000 0 93243188 rfl]; decide +kernel

theorem piece119 : (∏ t ∈ Finset.Ico 93243188 94043188, t) % 169916011 = 27051209 := by
  rw [piece_eq 169916011 93243188 100000 0 94043188 rfl]; decide +kernel

end W16
