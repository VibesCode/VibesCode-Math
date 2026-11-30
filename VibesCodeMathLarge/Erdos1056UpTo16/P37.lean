module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece148 : (∏ t ∈ Finset.Ico 115309734 116109734, t) % 169916011 = 95975028 := by
  rw [piece_eq 169916011 115309734 100000 0 116109734 rfl]; decide +kernel

theorem piece149 : (∏ t ∈ Finset.Ico 116109734 116909734, t) % 169916011 = 85343157 := by
  rw [piece_eq 169916011 116109734 100000 0 116909734 rfl]; decide +kernel

theorem piece150 : (∏ t ∈ Finset.Ico 116909734 117709734, t) % 169916011 = 98688293 := by
  rw [piece_eq 169916011 116909734 100000 0 117709734 rfl]; decide +kernel

theorem piece151 : (∏ t ∈ Finset.Ico 117709734 118509734, t) % 169916011 = 164714366 := by
  rw [piece_eq 169916011 117709734 100000 0 118509734 rfl]; decide +kernel

end W16
