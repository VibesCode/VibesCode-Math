module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece144 : (∏ t ∈ Finset.Ico 112109734 112909734, t) % 169916011 = 62782869 := by
  rw [piece_eq 169916011 112109734 100000 0 112909734 rfl]; decide +kernel

theorem piece145 : (∏ t ∈ Finset.Ico 112909734 113709734, t) % 169916011 = 155020820 := by
  rw [piece_eq 169916011 112909734 100000 0 113709734 rfl]; decide +kernel

theorem piece146 : (∏ t ∈ Finset.Ico 113709734 114509734, t) % 169916011 = 13992612 := by
  rw [piece_eq 169916011 113709734 100000 0 114509734 rfl]; decide +kernel

theorem piece147 : (∏ t ∈ Finset.Ico 114509734 115309734, t) % 169916011 = 3017994 := by
  rw [piece_eq 169916011 114509734 100000 0 115309734 rfl]; decide +kernel

end W16
