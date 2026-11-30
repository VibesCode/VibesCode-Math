module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece96 : (∏ t ∈ Finset.Ico 75449243 76249243, t) % 169916011 = 29351778 := by
  rw [piece_eq 169916011 75449243 100000 0 76249243 rfl]; decide +kernel

theorem piece97 : (∏ t ∈ Finset.Ico 76249243 77049243, t) % 169916011 = 71486409 := by
  rw [piece_eq 169916011 76249243 100000 0 77049243 rfl]; decide +kernel

theorem piece98 : (∏ t ∈ Finset.Ico 77049243 77849243, t) % 169916011 = 88762133 := by
  rw [piece_eq 169916011 77049243 100000 0 77849243 rfl]; decide +kernel

theorem piece99 : (∏ t ∈ Finset.Ico 77849243 78649243, t) % 169916011 = 161502971 := by
  rw [piece_eq 169916011 77849243 100000 0 78649243 rfl]; decide +kernel

end W16
