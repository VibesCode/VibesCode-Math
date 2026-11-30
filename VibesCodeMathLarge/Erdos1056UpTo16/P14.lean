module

public import VibesCodeMathLarge.Erdos1056UpTo16.Core

@[expose] public section

namespace W16

theorem piece56 : (∏ t ∈ Finset.Ico 44831452 45631452, t) % 169916011 = 19113983 := by
  rw [piece_eq 169916011 44831452 100000 0 45631452 rfl]; decide +kernel

theorem piece57 : (∏ t ∈ Finset.Ico 45631452 46431452, t) % 169916011 = 122206852 := by
  rw [piece_eq 169916011 45631452 100000 0 46431452 rfl]; decide +kernel

theorem piece58 : (∏ t ∈ Finset.Ico 46431452 46789288, t) % 169916011 = 153741431 := by
  rw [piece_eq 169916011 46431452 44729 4 46789288 rfl]; decide +kernel

theorem piece59 : (∏ t ∈ Finset.Ico 46789288 47589288, t) % 169916011 = 148879185 := by
  rw [piece_eq 169916011 46789288 100000 0 47589288 rfl]; decide +kernel

end W16
