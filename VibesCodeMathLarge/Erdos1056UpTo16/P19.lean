module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece76 : (∏ t ∈ Finset.Ico 59449243 60249243, t) % 169916011 = 32849974 := by
  rw [piece_eq 169916011 59449243 100000 0 60249243 rfl]; decide +kernel

theorem piece77 : (∏ t ∈ Finset.Ico 60249243 61049243, t) % 169916011 = 118530146 := by
  rw [piece_eq 169916011 60249243 100000 0 61049243 rfl]; decide +kernel

theorem piece78 : (∏ t ∈ Finset.Ico 61049243 61849243, t) % 169916011 = 35058057 := by
  rw [piece_eq 169916011 61049243 100000 0 61849243 rfl]; decide +kernel

theorem piece79 : (∏ t ∈ Finset.Ico 61849243 62649243, t) % 169916011 = 159289749 := by
  rw [piece_eq 169916011 61849243 100000 0 62649243 rfl]; decide +kernel

end W16
