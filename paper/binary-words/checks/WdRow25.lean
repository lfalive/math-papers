import WdSeed
import WdCover
import Mathlib.Tactic.IntervalCases

namespace BinaryDictionary

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def mask25 := wordMask 25 width 3 steps 4096
theorem dict25 : listed 25 3 mask25 = true := by decide +kernel
theorem clean25_0 : clear 25 mask25 0 128 = true := by decide +kernel
theorem clean25_1 : clear 25 mask25 128 128 = true := by decide +kernel
theorem clean25_2 : clear 25 mask25 256 128 = true := by decide +kernel
theorem clean25_3 : clear 25 mask25 384 128 = true := by decide +kernel
theorem clean25_4 : clear 25 mask25 512 128 = true := by decide +kernel
theorem clean25_5 : clear 25 mask25 640 128 = true := by decide +kernel
theorem clean25_6 : clear 25 mask25 768 128 = true := by decide +kernel
theorem clean25_7 : clear 25 mask25 896 128 = true := by decide +kernel
theorem clean25_8 : clear 25 mask25 1024 128 = true := by decide +kernel
theorem clean25_9 : clear 25 mask25 1152 128 = true := by decide +kernel
theorem clean25_10 : clear 25 mask25 1280 128 = true := by decide +kernel
theorem clean25_11 : clear 25 mask25 1408 128 = true := by decide +kernel
theorem clean25_12 : clear 25 mask25 1536 128 = true := by decide +kernel
theorem clean25_13 : clear 25 mask25 1664 128 = true := by decide +kernel
theorem clean25_14 : clear 25 mask25 1792 128 = true := by decide +kernel
theorem clean25_15 : clear 25 mask25 1920 128 = true := by decide +kernel
theorem clean25_16 : clear 25 mask25 2048 128 = true := by decide +kernel
theorem clean25_17 : clear 25 mask25 2176 128 = true := by decide +kernel
theorem clean25_18 : clear 25 mask25 2304 128 = true := by decide +kernel
theorem clean25_19 : clear 25 mask25 2432 128 = true := by decide +kernel
theorem clean25_20 : clear 25 mask25 2560 128 = true := by decide +kernel
theorem clean25_21 : clear 25 mask25 2688 128 = true := by decide +kernel
theorem clean25_22 : clear 25 mask25 2816 128 = true := by decide +kernel
theorem clean25_23 : clear 25 mask25 2944 128 = true := by decide +kernel
theorem clean25_24 : clear 25 mask25 3072 128 = true := by decide +kernel
theorem clean25_25 : clear 25 mask25 3200 128 = true := by decide +kernel
theorem clean25_26 : clear 25 mask25 3328 128 = true := by decide +kernel
theorem clean25_27 : clear 25 mask25 3456 128 = true := by decide +kernel
theorem clean25_28 : clear 25 mask25 3584 128 = true := by decide +kernel
theorem clean25_29 : clear 25 mask25 3712 128 = true := by decide +kernel
theorem clean25_30 : clear 25 mask25 3840 128 = true := by decide +kernel
theorem clean25_31 : clear 25 mask25 3968 128 = true := by decide +kernel

theorem bits25 : Table 25 3 mask25 := by
  refine table (a:=32) (t:=128) (by decide) (by decide) dict25 ?_
  intro j hj
  interval_cases j
  · exact clean25_0
  · exact clean25_1
  · exact clean25_2
  · exact clean25_3
  · exact clean25_4
  · exact clean25_5
  · exact clean25_6
  · exact clean25_7
  · exact clean25_8
  · exact clean25_9
  · exact clean25_10
  · exact clean25_11
  · exact clean25_12
  · exact clean25_13
  · exact clean25_14
  · exact clean25_15
  · exact clean25_16
  · exact clean25_17
  · exact clean25_18
  · exact clean25_19
  · exact clean25_20
  · exact clean25_21
  · exact clean25_22
  · exact clean25_23
  · exact clean25_24
  · exact clean25_25
  · exact clean25_26
  · exact clean25_27
  · exact clean25_28
  · exact clean25_29
  · exact clean25_30
  · exact clean25_31

def picks25 : List ℕ := [4482858, 5796074, 6169709, 6480438, 5811449, 4925193, 4679634, 6509538, 7815441, 7526559, 6588255, 5083049, 6644154, 6498140, 6746405, 5704845, 5228405, 6214779, 5516874, 5364249, 7407990, 7768941, 4226999, 4651281, 7742229, 7271009, 5930258, 6159446, 6921356, 4203984, 4819955, 4525439, 4849313, 6389226, 7432710, 8149155, 5921784, 8306190, 7313618, 5884985, 6053154, 8364981, 4609491, 7716128, 4672536, 5742273, 6757080, 6182958, 6836765, 6470979, 7450494, 5313723, 4760391, 6267309, 4681844, 6972110, 8013770, 6189285, 8317383, 6280133, 5438690, 6244995, 6084128, 6511643, 5660046, 4213635, 6229673, 7224644, 8059010, 8151696, 7445031, 6652373, 5830106, 7275851, 8328338, 6579689, 5737289, 4340606, 7483125, 6522035, 8112413, 8192279, 4560663, 5825624, 8094944, 5666115, 7394681, 6173834, 7532229, 5509566, 5145168, 5784176, 6374339, 7566050, 4621719, 4355264, 6375669, 6306458, 4386890, 7578428, 7062734, 5185140, 7532418, 5344031, 7676946, 8367240, 7954871, 4660299, 4571909, 7253184, 4388498, 5799564, 6006974, 6543878, 4582235, 7020104, 4729568, 5106186, 6054008, 7309491, 6167756, 5342204, 8137389, 5181279, 6872793, 5886294, 5038254, 7940288, 5514296, 4867575, 4977015, 5253351, 6310134, 6976401, 7697538, 4514271, 5351711, 6904776, 7867754, 4337153, 5414088, 6271650, 7494528, 5672039, 7853474, 5069084, 4593546, 5814866, 7141136, 7394219, 6179313, 5495624, 6299124, 5076104, 4665014, 7842119, 6516264, 5125203, 6311295, 6229095, 4273611, 5794094, 7325108, 7050266, 6054179, 4565309, 5538768, 5005679, 7631334, 7623179, 7588785, 6313416, 5269388, 6908025, 5128410, 6093425, 5529825, 7803111, 4874846, 5273876, 5726420, 7786598, 4636311, 6577328, 7816796, 6543885, 7852535, 6381188, 5701508, 8056739, 7445978, 5382584, 5129531, 8270886, 6236195, 5291553, 8279124, 6121023, 4965948, 5437494, 4781351, 4874000, 7684206, 5988036, 6879846, 4845719, 8096201, 7516623, 4562975, 5096498, 4698395, 5829126, 4877454, 6096801, 6753278, 5818745, 5336625, 7372938, 5153498, 7769934, 8189766, 6037551, 6922193, 6408740, 5519730, 5028051, 4526295, 8031044, 5182683, 7188248, 7930718, 6681030, 7029374, 7125573, 4390349, 5999690, 7996770, 7412525, 7633490, 8032284, 5599523, 5448989, 7951431, 4522470, 8250123, 5086745, 7936364, 4531940, 4744940, 5266151, 7458978, 6201819, 6089501, 6473646, 6258189, 7888901, 4386218, 7186556, 4814930, 4601820, 6338574, 4411548, 4432505, 6248570, 7698081, 5295359]
theorem cover25 : covered 25 mask25 picks25 = true := by decide +kernel
theorem band25 (n : ℕ) (hl : 2^25 ≤ n) (hu : n < 2*2^25) (he : Even n) :
    Pair PrimePair 25 (n) (Nat.log 2 25-1) := by
  rw [show Nat.log 2 25-1 = 3 by decide]
  exact certified (by decide) bits25 cover25 hl hu he

end BinaryDictionary

#print axioms BinaryDictionary.dict25
#print axioms BinaryDictionary.clean25_0
#print axioms BinaryDictionary.clean25_1
#print axioms BinaryDictionary.clean25_2
#print axioms BinaryDictionary.clean25_3
#print axioms BinaryDictionary.clean25_4
#print axioms BinaryDictionary.clean25_5
#print axioms BinaryDictionary.clean25_6
#print axioms BinaryDictionary.clean25_7
#print axioms BinaryDictionary.clean25_8
#print axioms BinaryDictionary.clean25_9
#print axioms BinaryDictionary.clean25_10
#print axioms BinaryDictionary.clean25_11
#print axioms BinaryDictionary.clean25_12
#print axioms BinaryDictionary.clean25_13
#print axioms BinaryDictionary.clean25_14
#print axioms BinaryDictionary.clean25_15
#print axioms BinaryDictionary.clean25_16
#print axioms BinaryDictionary.clean25_17
#print axioms BinaryDictionary.clean25_18
#print axioms BinaryDictionary.clean25_19
#print axioms BinaryDictionary.clean25_20
#print axioms BinaryDictionary.clean25_21
#print axioms BinaryDictionary.clean25_22
#print axioms BinaryDictionary.clean25_23
#print axioms BinaryDictionary.clean25_24
#print axioms BinaryDictionary.clean25_25
#print axioms BinaryDictionary.clean25_26
#print axioms BinaryDictionary.clean25_27
#print axioms BinaryDictionary.clean25_28
#print axioms BinaryDictionary.clean25_29
#print axioms BinaryDictionary.clean25_30
#print axioms BinaryDictionary.clean25_31
#print axioms BinaryDictionary.bits25
#print axioms BinaryDictionary.cover25
#print axioms BinaryDictionary.band25
