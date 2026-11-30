module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece16 : (∏ t ∈ Finset.Ico 14109628 14909628, t) % 169916011 = 163318061 := by
  rw [piece_eq 169916011 14109628 100000 0 14909628 rfl]; decide +kernel

theorem piece17 : (∏ t ∈ Finset.Ico 14909628 15709628, t) % 169916011 = 128600835 := by
  rw [piece_eq 169916011 14909628 100000 0 15709628 rfl]; decide +kernel

theorem piece18 : (∏ t ∈ Finset.Ico 15709628 16509628, t) % 169916011 = 126252662 := by
  rw [piece_eq 169916011 15709628 100000 0 16509628 rfl]; decide +kernel

theorem piece19 : (∏ t ∈ Finset.Ico 16509628 17309628, t) % 169916011 = 121127282 := by
  rw [piece_eq 169916011 16509628 100000 0 17309628 rfl]; decide +kernel

end W16
