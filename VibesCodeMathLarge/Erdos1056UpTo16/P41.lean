module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece164 : (∏ t ∈ Finset.Ico 127683196 128483196, t) % 169916011 = 130594800 := by
  rw [piece_eq 169916011 127683196 100000 0 128483196 rfl]; decide +kernel

theorem piece165 : (∏ t ∈ Finset.Ico 128483196 129283196, t) % 169916011 = 165332015 := by
  rw [piece_eq 169916011 128483196 100000 0 129283196 rfl]; decide +kernel

theorem piece166 : (∏ t ∈ Finset.Ico 129283196 129898422, t) % 169916011 = 128170394 := by
  rw [piece_eq 169916011 129283196 76903 2 129898422 rfl]; decide +kernel

theorem piece167 : (∏ t ∈ Finset.Ico 129898422 130698422, t) % 169916011 = 17512364 := by
  rw [piece_eq 169916011 129898422 100000 0 130698422 rfl]; decide +kernel

end W16
