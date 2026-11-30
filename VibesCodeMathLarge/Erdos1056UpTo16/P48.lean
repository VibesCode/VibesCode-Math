module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece192 : (∏ t ∈ Finset.Ico 148798173 149598173, t) % 169916011 = 159684716 := by
  rw [piece_eq 169916011 148798173 100000 0 149598173 rfl]; decide +kernel

theorem piece193 : (∏ t ∈ Finset.Ico 149598173 150398173, t) % 169916011 = 143450201 := by
  rw [piece_eq 169916011 149598173 100000 0 150398173 rfl]; decide +kernel

theorem piece194 : (∏ t ∈ Finset.Ico 150398173 151198173, t) % 169916011 = 92256924 := by
  rw [piece_eq 169916011 150398173 100000 0 151198173 rfl]; decide +kernel

theorem piece195 : (∏ t ∈ Finset.Ico 151198173 151727984, t) % 169916011 = 8857635 := by
  rw [piece_eq 169916011 151198173 66226 3 151727984 rfl]; decide +kernel

end W16
