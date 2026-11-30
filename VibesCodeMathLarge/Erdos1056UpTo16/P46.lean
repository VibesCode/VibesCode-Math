module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece184 : (∏ t ∈ Finset.Ico 143498422 144298422, t) % 169916011 = 153095150 := by
  rw [piece_eq 169916011 143498422 100000 0 144298422 rfl]; decide +kernel

theorem piece185 : (∏ t ∈ Finset.Ico 144298422 144445797, t) % 169916011 = 40650498 := by
  rw [piece_eq 169916011 144298422 18421 7 144445797 rfl]; decide +kernel

theorem piece186 : (∏ t ∈ Finset.Ico 144445797 145245797, t) % 169916011 = 92504858 := by
  rw [piece_eq 169916011 144445797 100000 0 145245797 rfl]; decide +kernel

theorem piece187 : (∏ t ∈ Finset.Ico 145245797 145598173, t) % 169916011 = 119409454 := by
  rw [piece_eq 169916011 145245797 44047 0 145598173 rfl]; decide +kernel

end W16
