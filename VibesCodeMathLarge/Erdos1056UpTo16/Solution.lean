module

public import Mathlib
public import FormalConjectures.ErdosProblems.«1056»
public import VibesCodeMathLarge.Erdos1056UpTo16.Core
public import VibesCodeMathLarge.Erdos1056UpTo16.P00
public import VibesCodeMathLarge.Erdos1056UpTo16.P01
public import VibesCodeMathLarge.Erdos1056UpTo16.P02
public import VibesCodeMathLarge.Erdos1056UpTo16.P03
public import VibesCodeMathLarge.Erdos1056UpTo16.P04
public import VibesCodeMathLarge.Erdos1056UpTo16.P05
public import VibesCodeMathLarge.Erdos1056UpTo16.P06
public import VibesCodeMathLarge.Erdos1056UpTo16.P07
public import VibesCodeMathLarge.Erdos1056UpTo16.P08
public import VibesCodeMathLarge.Erdos1056UpTo16.P09
public import VibesCodeMathLarge.Erdos1056UpTo16.P10
public import VibesCodeMathLarge.Erdos1056UpTo16.P11
public import VibesCodeMathLarge.Erdos1056UpTo16.P12
public import VibesCodeMathLarge.Erdos1056UpTo16.P13
public import VibesCodeMathLarge.Erdos1056UpTo16.P14
public import VibesCodeMathLarge.Erdos1056UpTo16.P15
public import VibesCodeMathLarge.Erdos1056UpTo16.P16
public import VibesCodeMathLarge.Erdos1056UpTo16.P17
public import VibesCodeMathLarge.Erdos1056UpTo16.P18
public import VibesCodeMathLarge.Erdos1056UpTo16.P19
public import VibesCodeMathLarge.Erdos1056UpTo16.P20
public import VibesCodeMathLarge.Erdos1056UpTo16.P21
public import VibesCodeMathLarge.Erdos1056UpTo16.P22
public import VibesCodeMathLarge.Erdos1056UpTo16.P23
public import VibesCodeMathLarge.Erdos1056UpTo16.P24
public import VibesCodeMathLarge.Erdos1056UpTo16.P25
public import VibesCodeMathLarge.Erdos1056UpTo16.P26
public import VibesCodeMathLarge.Erdos1056UpTo16.P27
public import VibesCodeMathLarge.Erdos1056UpTo16.P28
public import VibesCodeMathLarge.Erdos1056UpTo16.P29
public import VibesCodeMathLarge.Erdos1056UpTo16.P30
public import VibesCodeMathLarge.Erdos1056UpTo16.P31
public import VibesCodeMathLarge.Erdos1056UpTo16.P32
public import VibesCodeMathLarge.Erdos1056UpTo16.P33
public import VibesCodeMathLarge.Erdos1056UpTo16.P34
public import VibesCodeMathLarge.Erdos1056UpTo16.P35
public import VibesCodeMathLarge.Erdos1056UpTo16.P36
public import VibesCodeMathLarge.Erdos1056UpTo16.P37
public import VibesCodeMathLarge.Erdos1056UpTo16.P38
public import VibesCodeMathLarge.Erdos1056UpTo16.P39
public import VibesCodeMathLarge.Erdos1056UpTo16.P40
public import VibesCodeMathLarge.Erdos1056UpTo16.P41
public import VibesCodeMathLarge.Erdos1056UpTo16.P42
public import VibesCodeMathLarge.Erdos1056UpTo16.P43
public import VibesCodeMathLarge.Erdos1056UpTo16.P44
public import VibesCodeMathLarge.Erdos1056UpTo16.P45
public import VibesCodeMathLarge.Erdos1056UpTo16.P46
public import VibesCodeMathLarge.Erdos1056UpTo16.P47
public import VibesCodeMathLarge.Erdos1056UpTo16.P48
public import VibesCodeMathLarge.Erdos1056UpTo16.P49
public import VibesCodeMathLarge.Erdos1056UpTo16.P50

@[expose] public section

namespace W16

theorem iv0 : (∏ x ∈ Finset.Ico 1309628 18412282, x) ≡ 1 [MOD 169916011] := by
  unfold Nat.ModEq
  rw [split 169916011 1309628 2109628 18412282 (by norm_num) (by norm_num), piece0, split 169916011 2109628 2909628 18412282 (by norm_num) (by norm_num), piece1, split 169916011 2909628 3709628 18412282 (by norm_num) (by norm_num), piece2, split 169916011 3709628 4509628 18412282 (by norm_num) (by norm_num), piece3, split 169916011 4509628 5309628 18412282 (by norm_num) (by norm_num), piece4, split 169916011 5309628 6109628 18412282 (by norm_num) (by norm_num), piece5, split 169916011 6109628 6909628 18412282 (by norm_num) (by norm_num), piece6, split 169916011 6909628 7709628 18412282 (by norm_num) (by norm_num), piece7, split 169916011 7709628 8509628 18412282 (by norm_num) (by norm_num), piece8, split 169916011 8509628 9309628 18412282 (by norm_num) (by norm_num), piece9, split 169916011 9309628 10109628 18412282 (by norm_num) (by norm_num), piece10, split 169916011 10109628 10909628 18412282 (by norm_num) (by norm_num), piece11, split 169916011 10909628 11709628 18412282 (by norm_num) (by norm_num), piece12, split 169916011 11709628 12509628 18412282 (by norm_num) (by norm_num), piece13, split 169916011 12509628 13309628 18412282 (by norm_num) (by norm_num), piece14, split 169916011 13309628 14109628 18412282 (by norm_num) (by norm_num), piece15, split 169916011 14109628 14909628 18412282 (by norm_num) (by norm_num), piece16, split 169916011 14909628 15709628 18412282 (by norm_num) (by norm_num), piece17, split 169916011 15709628 16509628 18412282 (by norm_num) (by norm_num), piece18, split 169916011 16509628 17309628 18412282 (by norm_num) (by norm_num), piece19, split 169916011 17309628 18109628 18412282 (by norm_num) (by norm_num), piece20, piece21]

theorem iv1 : (∏ x ∈ Finset.Ico 18412282 44736403, x) ≡ 1 [MOD 169916011] := by
  unfold Nat.ModEq
  rw [split 169916011 18412282 19212282 44736403 (by norm_num) (by norm_num), piece22, split 169916011 19212282 20012282 44736403 (by norm_num) (by norm_num), piece23, split 169916011 20012282 20812282 44736403 (by norm_num) (by norm_num), piece24, split 169916011 20812282 21612282 44736403 (by norm_num) (by norm_num), piece25, split 169916011 21612282 22412282 44736403 (by norm_num) (by norm_num), piece26, split 169916011 22412282 23212282 44736403 (by norm_num) (by norm_num), piece27, split 169916011 23212282 24012282 44736403 (by norm_num) (by norm_num), piece28, split 169916011 24012282 24812282 44736403 (by norm_num) (by norm_num), piece29, split 169916011 24812282 25612282 44736403 (by norm_num) (by norm_num), piece30, split 169916011 25612282 26412282 44736403 (by norm_num) (by norm_num), piece31, split 169916011 26412282 27212282 44736403 (by norm_num) (by norm_num), piece32, split 169916011 27212282 28012282 44736403 (by norm_num) (by norm_num), piece33, split 169916011 28012282 28812282 44736403 (by norm_num) (by norm_num), piece34, split 169916011 28812282 29612282 44736403 (by norm_num) (by norm_num), piece35, split 169916011 29612282 30412282 44736403 (by norm_num) (by norm_num), piece36, split 169916011 30412282 31212282 44736403 (by norm_num) (by norm_num), piece37, split 169916011 31212282 32012282 44736403 (by norm_num) (by norm_num), piece38, split 169916011 32012282 32812282 44736403 (by norm_num) (by norm_num), piece39, split 169916011 32812282 33612282 44736403 (by norm_num) (by norm_num), piece40, split 169916011 33612282 34412282 44736403 (by norm_num) (by norm_num), piece41, split 169916011 34412282 35212282 44736403 (by norm_num) (by norm_num), piece42, split 169916011 35212282 36012282 44736403 (by norm_num) (by norm_num), piece43, split 169916011 36012282 36812282 44736403 (by norm_num) (by norm_num), piece44, split 169916011 36812282 37612282 44736403 (by norm_num) (by norm_num), piece45, split 169916011 37612282 38412282 44736403 (by norm_num) (by norm_num), piece46, split 169916011 38412282 39212282 44736403 (by norm_num) (by norm_num), piece47, split 169916011 39212282 40012282 44736403 (by norm_num) (by norm_num), piece48, split 169916011 40012282 40812282 44736403 (by norm_num) (by norm_num), piece49, split 169916011 40812282 41612282 44736403 (by norm_num) (by norm_num), piece50, split 169916011 41612282 42412282 44736403 (by norm_num) (by norm_num), piece51, split 169916011 42412282 43212282 44736403 (by norm_num) (by norm_num), piece52, split 169916011 43212282 44012282 44736403 (by norm_num) (by norm_num), piece53, piece54]

theorem iv2 : (∏ x ∈ Finset.Ico 44736403 44831452, x) ≡ 1 [MOD 169916011] := by
  unfold Nat.ModEq
  rw [piece55]

theorem iv3 : (∏ x ∈ Finset.Ico 44831452 46789288, x) ≡ 1 [MOD 169916011] := by
  unfold Nat.ModEq
  rw [split 169916011 44831452 45631452 46789288 (by norm_num) (by norm_num), piece56, split 169916011 45631452 46431452 46789288 (by norm_num) (by norm_num), piece57, piece58]

theorem iv4 : (∏ x ∈ Finset.Ico 46789288 57243055, x) ≡ 1 [MOD 169916011] := by
  unfold Nat.ModEq
  rw [split 169916011 46789288 47589288 57243055 (by norm_num) (by norm_num), piece59, split 169916011 47589288 48389288 57243055 (by norm_num) (by norm_num), piece60, split 169916011 48389288 49189288 57243055 (by norm_num) (by norm_num), piece61, split 169916011 49189288 49989288 57243055 (by norm_num) (by norm_num), piece62, split 169916011 49989288 50789288 57243055 (by norm_num) (by norm_num), piece63, split 169916011 50789288 51589288 57243055 (by norm_num) (by norm_num), piece64, split 169916011 51589288 52389288 57243055 (by norm_num) (by norm_num), piece65, split 169916011 52389288 53189288 57243055 (by norm_num) (by norm_num), piece66, split 169916011 53189288 53989288 57243055 (by norm_num) (by norm_num), piece67, split 169916011 53989288 54789288 57243055 (by norm_num) (by norm_num), piece68, split 169916011 54789288 55589288 57243055 (by norm_num) (by norm_num), piece69, split 169916011 55589288 56389288 57243055 (by norm_num) (by norm_num), piece70, split 169916011 56389288 57189288 57243055 (by norm_num) (by norm_num), piece71, piece72]

theorem iv5 : (∏ x ∈ Finset.Ico 57243055 59449243, x) ≡ 1 [MOD 169916011] := by
  unfold Nat.ModEq
  rw [split 169916011 57243055 58043055 59449243 (by norm_num) (by norm_num), piece73, split 169916011 58043055 58843055 59449243 (by norm_num) (by norm_num), piece74, piece75]

theorem iv6 : (∏ x ∈ Finset.Ico 59449243 86843188, x) ≡ 1 [MOD 169916011] := by
  unfold Nat.ModEq
  rw [split 169916011 59449243 60249243 86843188 (by norm_num) (by norm_num), piece76, split 169916011 60249243 61049243 86843188 (by norm_num) (by norm_num), piece77, split 169916011 61049243 61849243 86843188 (by norm_num) (by norm_num), piece78, split 169916011 61849243 62649243 86843188 (by norm_num) (by norm_num), piece79, split 169916011 62649243 63449243 86843188 (by norm_num) (by norm_num), piece80, split 169916011 63449243 64249243 86843188 (by norm_num) (by norm_num), piece81, split 169916011 64249243 65049243 86843188 (by norm_num) (by norm_num), piece82, split 169916011 65049243 65849243 86843188 (by norm_num) (by norm_num), piece83, split 169916011 65849243 66649243 86843188 (by norm_num) (by norm_num), piece84, split 169916011 66649243 67449243 86843188 (by norm_num) (by norm_num), piece85, split 169916011 67449243 68249243 86843188 (by norm_num) (by norm_num), piece86, split 169916011 68249243 69049243 86843188 (by norm_num) (by norm_num), piece87, split 169916011 69049243 69849243 86843188 (by norm_num) (by norm_num), piece88, split 169916011 69849243 70649243 86843188 (by norm_num) (by norm_num), piece89, split 169916011 70649243 71449243 86843188 (by norm_num) (by norm_num), piece90, split 169916011 71449243 72249243 86843188 (by norm_num) (by norm_num), piece91, split 169916011 72249243 73049243 86843188 (by norm_num) (by norm_num), piece92, split 169916011 73049243 73849243 86843188 (by norm_num) (by norm_num), piece93, split 169916011 73849243 74649243 86843188 (by norm_num) (by norm_num), piece94, split 169916011 74649243 75449243 86843188 (by norm_num) (by norm_num), piece95, split 169916011 75449243 76249243 86843188 (by norm_num) (by norm_num), piece96, split 169916011 76249243 77049243 86843188 (by norm_num) (by norm_num), piece97, split 169916011 77049243 77849243 86843188 (by norm_num) (by norm_num), piece98, split 169916011 77849243 78649243 86843188 (by norm_num) (by norm_num), piece99, split 169916011 78649243 79449243 86843188 (by norm_num) (by norm_num), piece100, split 169916011 79449243 80249243 86843188 (by norm_num) (by norm_num), piece101, split 169916011 80249243 81049243 86843188 (by norm_num) (by norm_num), piece102, split 169916011 81049243 81849243 86843188 (by norm_num) (by norm_num), piece103, split 169916011 81849243 82649243 86843188 (by norm_num) (by norm_num), piece104, split 169916011 82649243 83449243 86843188 (by norm_num) (by norm_num), piece105, split 169916011 83449243 84249243 86843188 (by norm_num) (by norm_num), piece106, split 169916011 84249243 85049243 86843188 (by norm_num) (by norm_num), piece107, split 169916011 85049243 85849243 86843188 (by norm_num) (by norm_num), piece108, split 169916011 85849243 86649243 86843188 (by norm_num) (by norm_num), piece109, piece110]

theorem iv7 : (∏ x ∈ Finset.Ico 86843188 108076991, x) ≡ 1 [MOD 169916011] := by
  unfold Nat.ModEq
  rw [split 169916011 86843188 87643188 108076991 (by norm_num) (by norm_num), piece111, split 169916011 87643188 88443188 108076991 (by norm_num) (by norm_num), piece112, split 169916011 88443188 89243188 108076991 (by norm_num) (by norm_num), piece113, split 169916011 89243188 90043188 108076991 (by norm_num) (by norm_num), piece114, split 169916011 90043188 90843188 108076991 (by norm_num) (by norm_num), piece115, split 169916011 90843188 91643188 108076991 (by norm_num) (by norm_num), piece116, split 169916011 91643188 92443188 108076991 (by norm_num) (by norm_num), piece117, split 169916011 92443188 93243188 108076991 (by norm_num) (by norm_num), piece118, split 169916011 93243188 94043188 108076991 (by norm_num) (by norm_num), piece119, split 169916011 94043188 94843188 108076991 (by norm_num) (by norm_num), piece120, split 169916011 94843188 95643188 108076991 (by norm_num) (by norm_num), piece121, split 169916011 95643188 96443188 108076991 (by norm_num) (by norm_num), piece122, split 169916011 96443188 97243188 108076991 (by norm_num) (by norm_num), piece123, split 169916011 97243188 98043188 108076991 (by norm_num) (by norm_num), piece124, split 169916011 98043188 98843188 108076991 (by norm_num) (by norm_num), piece125, split 169916011 98843188 99643188 108076991 (by norm_num) (by norm_num), piece126, split 169916011 99643188 100443188 108076991 (by norm_num) (by norm_num), piece127, split 169916011 100443188 101243188 108076991 (by norm_num) (by norm_num), piece128, split 169916011 101243188 102043188 108076991 (by norm_num) (by norm_num), piece129, split 169916011 102043188 102843188 108076991 (by norm_num) (by norm_num), piece130, split 169916011 102843188 103643188 108076991 (by norm_num) (by norm_num), piece131, split 169916011 103643188 104443188 108076991 (by norm_num) (by norm_num), piece132, split 169916011 104443188 105243188 108076991 (by norm_num) (by norm_num), piece133, split 169916011 105243188 106043188 108076991 (by norm_num) (by norm_num), piece134, split 169916011 106043188 106843188 108076991 (by norm_num) (by norm_num), piece135, split 169916011 106843188 107643188 108076991 (by norm_num) (by norm_num), piece136, piece137]

theorem iv8 : (∏ x ∈ Finset.Ico 108076991 108853378, x) ≡ 1 [MOD 169916011] := by
  unfold Nat.ModEq
  rw [piece138]

theorem iv9 : (∏ x ∈ Finset.Ico 108853378 111309734, x) ≡ 1 [MOD 169916011] := by
  unfold Nat.ModEq
  rw [split 169916011 108853378 109653378 111309734 (by norm_num) (by norm_num), piece139, split 169916011 109653378 110453378 111309734 (by norm_num) (by norm_num), piece140, split 169916011 110453378 111253378 111309734 (by norm_num) (by norm_num), piece141, piece142]

theorem iv10 : (∏ x ∈ Finset.Ico 111309734 121283196, x) ≡ 1 [MOD 169916011] := by
  unfold Nat.ModEq
  rw [split 169916011 111309734 112109734 121283196 (by norm_num) (by norm_num), piece143, split 169916011 112109734 112909734 121283196 (by norm_num) (by norm_num), piece144, split 169916011 112909734 113709734 121283196 (by norm_num) (by norm_num), piece145, split 169916011 113709734 114509734 121283196 (by norm_num) (by norm_num), piece146, split 169916011 114509734 115309734 121283196 (by norm_num) (by norm_num), piece147, split 169916011 115309734 116109734 121283196 (by norm_num) (by norm_num), piece148, split 169916011 116109734 116909734 121283196 (by norm_num) (by norm_num), piece149, split 169916011 116909734 117709734 121283196 (by norm_num) (by norm_num), piece150, split 169916011 117709734 118509734 121283196 (by norm_num) (by norm_num), piece151, split 169916011 118509734 119309734 121283196 (by norm_num) (by norm_num), piece152, split 169916011 119309734 120109734 121283196 (by norm_num) (by norm_num), piece153, split 169916011 120109734 120909734 121283196 (by norm_num) (by norm_num), piece154, piece155]

theorem iv11 : (∏ x ∈ Finset.Ico 121283196 129898422, x) ≡ 1 [MOD 169916011] := by
  unfold Nat.ModEq
  rw [split 169916011 121283196 122083196 129898422 (by norm_num) (by norm_num), piece156, split 169916011 122083196 122883196 129898422 (by norm_num) (by norm_num), piece157, split 169916011 122883196 123683196 129898422 (by norm_num) (by norm_num), piece158, split 169916011 123683196 124483196 129898422 (by norm_num) (by norm_num), piece159, split 169916011 124483196 125283196 129898422 (by norm_num) (by norm_num), piece160, split 169916011 125283196 126083196 129898422 (by norm_num) (by norm_num), piece161, split 169916011 126083196 126883196 129898422 (by norm_num) (by norm_num), piece162, split 169916011 126883196 127683196 129898422 (by norm_num) (by norm_num), piece163, split 169916011 127683196 128483196 129898422 (by norm_num) (by norm_num), piece164, split 169916011 128483196 129283196 129898422 (by norm_num) (by norm_num), piece165, piece166]

theorem iv12 : (∏ x ∈ Finset.Ico 129898422 144445797, x) ≡ 1 [MOD 169916011] := by
  unfold Nat.ModEq
  rw [split 169916011 129898422 130698422 144445797 (by norm_num) (by norm_num), piece167, split 169916011 130698422 131498422 144445797 (by norm_num) (by norm_num), piece168, split 169916011 131498422 132298422 144445797 (by norm_num) (by norm_num), piece169, split 169916011 132298422 133098422 144445797 (by norm_num) (by norm_num), piece170, split 169916011 133098422 133898422 144445797 (by norm_num) (by norm_num), piece171, split 169916011 133898422 134698422 144445797 (by norm_num) (by norm_num), piece172, split 169916011 134698422 135498422 144445797 (by norm_num) (by norm_num), piece173, split 169916011 135498422 136298422 144445797 (by norm_num) (by norm_num), piece174, split 169916011 136298422 137098422 144445797 (by norm_num) (by norm_num), piece175, split 169916011 137098422 137898422 144445797 (by norm_num) (by norm_num), piece176, split 169916011 137898422 138698422 144445797 (by norm_num) (by norm_num), piece177, split 169916011 138698422 139498422 144445797 (by norm_num) (by norm_num), piece178, split 169916011 139498422 140298422 144445797 (by norm_num) (by norm_num), piece179, split 169916011 140298422 141098422 144445797 (by norm_num) (by norm_num), piece180, split 169916011 141098422 141898422 144445797 (by norm_num) (by norm_num), piece181, split 169916011 141898422 142698422 144445797 (by norm_num) (by norm_num), piece182, split 169916011 142698422 143498422 144445797 (by norm_num) (by norm_num), piece183, split 169916011 143498422 144298422 144445797 (by norm_num) (by norm_num), piece184, piece185]

theorem iv13 : (∏ x ∈ Finset.Ico 144445797 145598173, x) ≡ 1 [MOD 169916011] := by
  unfold Nat.ModEq
  rw [split 169916011 144445797 145245797 145598173 (by norm_num) (by norm_num), piece186, piece187]

theorem iv14 : (∏ x ∈ Finset.Ico 145598173 151727984, x) ≡ 1 [MOD 169916011] := by
  unfold Nat.ModEq
  rw [split 169916011 145598173 146398173 151727984 (by norm_num) (by norm_num), piece188, split 169916011 146398173 147198173 151727984 (by norm_num) (by norm_num), piece189, split 169916011 147198173 147998173 151727984 (by norm_num) (by norm_num), piece190, split 169916011 147998173 148798173 151727984 (by norm_num) (by norm_num), piece191, split 169916011 148798173 149598173 151727984 (by norm_num) (by norm_num), piece192, split 169916011 149598173 150398173 151727984 (by norm_num) (by norm_num), piece193, split 169916011 150398173 151198173 151727984 (by norm_num) (by norm_num), piece194, piece195]

theorem iv15 : (∏ x ∈ Finset.Ico 151727984 157387060, x) ≡ 1 [MOD 169916011] := by
  unfold Nat.ModEq
  rw [split 169916011 151727984 152527984 157387060 (by norm_num) (by norm_num), piece196, split 169916011 152527984 153327984 157387060 (by norm_num) (by norm_num), piece197, split 169916011 153327984 154127984 157387060 (by norm_num) (by norm_num), piece198, split 169916011 154127984 154927984 157387060 (by norm_num) (by norm_num), piece199, split 169916011 154927984 155727984 157387060 (by norm_num) (by norm_num), piece200, split 169916011 155727984 156527984 157387060 (by norm_num) (by norm_num), piece201, split 169916011 156527984 157327984 157387060 (by norm_num) (by norm_num), piece202, piece203]

def B (j : ℕ) : ℕ := [1309628, 18412282, 44736403, 44831452, 46789288, 57243055, 59449243, 86843188, 108076991, 108853378, 111309734, 121283196, 129898422, 144445797, 145598173, 151727984, 157387060].getD j 0

lemma B_lt : ∀ j < 16, B j < B (j + 1) := by decide

lemma B_iv : ∀ j < 16, (∏ x ∈ Finset.Ico (B j) (B (j + 1)), x) ≡ 1 [MOD 169916011] := by
  intro j hj
  interval_cases j
  · exact iv0
  · exact iv1
  · exact iv2
  · exact iv3
  · exact iv4
  · exact iv5
  · exact iv6
  · exact iv7
  · exact iv8
  · exact iv9
  · exact iv10
  · exact iv11
  · exact iv12
  · exact iv13
  · exact iv14
  · exact iv15

end W16

open W16 in
theorem erdos_1056_up_to_sixteen :
    ∀ k : ℕ, 2 ≤ k → k ≤ 16 → ∃ (p : ℕ) (_ : p.Prime) (b : Fin (k + 1) → ℕ) (_ : StrictMono b),
      Erdos1056.AllModProdEqualsOne p b := by
  intro k hk2 hkK
  refine ⟨169916011, by norm_num, fun i => B i.val, ?_, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    simpa using B_lt i.val (by omega)
  · intro i
    have hv : ((i.castSucc + 1 : Fin (k + 1)) : ℕ) = i.val + 1 := by
      rw [Fin.val_add, Fin.val_castSucc, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [hv, Fin.val_castSucc]
    exact B_iv i.val (by omega)
