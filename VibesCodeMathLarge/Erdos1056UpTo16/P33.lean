module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece132 : (∏ t ∈ Finset.Ico 103643188 104443188, t) % 169916011 = 137494828 := by
  rw [piece_eq 169916011 103643188 100000 0 104443188 rfl]; decide +kernel

theorem piece133 : (∏ t ∈ Finset.Ico 104443188 105243188, t) % 169916011 = 63083404 := by
  rw [piece_eq 169916011 104443188 100000 0 105243188 rfl]; decide +kernel

theorem piece134 : (∏ t ∈ Finset.Ico 105243188 106043188, t) % 169916011 = 119872466 := by
  rw [piece_eq 169916011 105243188 100000 0 106043188 rfl]; decide +kernel

theorem piece135 : (∏ t ∈ Finset.Ico 106043188 106843188, t) % 169916011 = 142414131 := by
  rw [piece_eq 169916011 106043188 100000 0 106843188 rfl]; decide +kernel

end W16
