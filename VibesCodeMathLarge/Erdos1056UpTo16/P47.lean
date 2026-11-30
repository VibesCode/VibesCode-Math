module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece188 : (∏ t ∈ Finset.Ico 145598173 146398173, t) % 169916011 = 148559366 := by
  rw [piece_eq 169916011 145598173 100000 0 146398173 rfl]; decide +kernel

theorem piece189 : (∏ t ∈ Finset.Ico 146398173 147198173, t) % 169916011 = 132292292 := by
  rw [piece_eq 169916011 146398173 100000 0 147198173 rfl]; decide +kernel

theorem piece190 : (∏ t ∈ Finset.Ico 147198173 147998173, t) % 169916011 = 78047554 := by
  rw [piece_eq 169916011 147198173 100000 0 147998173 rfl]; decide +kernel

theorem piece191 : (∏ t ∈ Finset.Ico 147998173 148798173, t) % 169916011 = 26336236 := by
  rw [piece_eq 169916011 147998173 100000 0 148798173 rfl]; decide +kernel

end W16
