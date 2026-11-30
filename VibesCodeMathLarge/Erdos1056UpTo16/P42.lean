module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece168 : (∏ t ∈ Finset.Ico 130698422 131498422, t) % 169916011 = 58868143 := by
  rw [piece_eq 169916011 130698422 100000 0 131498422 rfl]; decide +kernel

theorem piece169 : (∏ t ∈ Finset.Ico 131498422 132298422, t) % 169916011 = 124703454 := by
  rw [piece_eq 169916011 131498422 100000 0 132298422 rfl]; decide +kernel

theorem piece170 : (∏ t ∈ Finset.Ico 132298422 133098422, t) % 169916011 = 56988538 := by
  rw [piece_eq 169916011 132298422 100000 0 133098422 rfl]; decide +kernel

theorem piece171 : (∏ t ∈ Finset.Ico 133098422 133898422, t) % 169916011 = 69077117 := by
  rw [piece_eq 169916011 133098422 100000 0 133898422 rfl]; decide +kernel

end W16
