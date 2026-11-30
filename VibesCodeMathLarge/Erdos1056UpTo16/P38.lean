module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece152 : (∏ t ∈ Finset.Ico 118509734 119309734, t) % 169916011 = 97789179 := by
  rw [piece_eq 169916011 118509734 100000 0 119309734 rfl]; decide +kernel

theorem piece153 : (∏ t ∈ Finset.Ico 119309734 120109734, t) % 169916011 = 59078029 := by
  rw [piece_eq 169916011 119309734 100000 0 120109734 rfl]; decide +kernel

theorem piece154 : (∏ t ∈ Finset.Ico 120109734 120909734, t) % 169916011 = 65479122 := by
  rw [piece_eq 169916011 120109734 100000 0 120909734 rfl]; decide +kernel

theorem piece155 : (∏ t ∈ Finset.Ico 120909734 121283196, t) % 169916011 = 117119953 := by
  rw [piece_eq 169916011 120909734 46682 6 121283196 rfl]; decide +kernel

end W16
