import WdSeed
import WdCover
import Mathlib.Tactic.IntervalCases

namespace BinaryDictionary

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def mask26 := wordMask 26 width 3 steps 5888
theorem dict26 : listed 26 3 mask26 = true := by decide +kernel
theorem clean26_0 : clear 26 mask26 0 128 = true := by decide +kernel
theorem clean26_1 : clear 26 mask26 128 128 = true := by decide +kernel
theorem clean26_2 : clear 26 mask26 256 128 = true := by decide +kernel
theorem clean26_3 : clear 26 mask26 384 128 = true := by decide +kernel
theorem clean26_4 : clear 26 mask26 512 128 = true := by decide +kernel
theorem clean26_5 : clear 26 mask26 640 128 = true := by decide +kernel
theorem clean26_6 : clear 26 mask26 768 128 = true := by decide +kernel
theorem clean26_7 : clear 26 mask26 896 128 = true := by decide +kernel
theorem clean26_8 : clear 26 mask26 1024 128 = true := by decide +kernel
theorem clean26_9 : clear 26 mask26 1152 128 = true := by decide +kernel
theorem clean26_10 : clear 26 mask26 1280 128 = true := by decide +kernel
theorem clean26_11 : clear 26 mask26 1408 128 = true := by decide +kernel
theorem clean26_12 : clear 26 mask26 1536 128 = true := by decide +kernel
theorem clean26_13 : clear 26 mask26 1664 128 = true := by decide +kernel
theorem clean26_14 : clear 26 mask26 1792 128 = true := by decide +kernel
theorem clean26_15 : clear 26 mask26 1920 128 = true := by decide +kernel
theorem clean26_16 : clear 26 mask26 2048 128 = true := by decide +kernel
theorem clean26_17 : clear 26 mask26 2176 128 = true := by decide +kernel
theorem clean26_18 : clear 26 mask26 2304 128 = true := by decide +kernel
theorem clean26_19 : clear 26 mask26 2432 128 = true := by decide +kernel
theorem clean26_20 : clear 26 mask26 2560 128 = true := by decide +kernel
theorem clean26_21 : clear 26 mask26 2688 128 = true := by decide +kernel
theorem clean26_22 : clear 26 mask26 2816 128 = true := by decide +kernel
theorem clean26_23 : clear 26 mask26 2944 128 = true := by decide +kernel
theorem clean26_24 : clear 26 mask26 3072 128 = true := by decide +kernel
theorem clean26_25 : clear 26 mask26 3200 128 = true := by decide +kernel
theorem clean26_26 : clear 26 mask26 3328 128 = true := by decide +kernel
theorem clean26_27 : clear 26 mask26 3456 128 = true := by decide +kernel
theorem clean26_28 : clear 26 mask26 3584 128 = true := by decide +kernel
theorem clean26_29 : clear 26 mask26 3712 128 = true := by decide +kernel
theorem clean26_30 : clear 26 mask26 3840 128 = true := by decide +kernel
theorem clean26_31 : clear 26 mask26 3968 128 = true := by decide +kernel
theorem clean26_32 : clear 26 mask26 4096 128 = true := by decide +kernel
theorem clean26_33 : clear 26 mask26 4224 128 = true := by decide +kernel
theorem clean26_34 : clear 26 mask26 4352 128 = true := by decide +kernel
theorem clean26_35 : clear 26 mask26 4480 128 = true := by decide +kernel
theorem clean26_36 : clear 26 mask26 4608 128 = true := by decide +kernel
theorem clean26_37 : clear 26 mask26 4736 128 = true := by decide +kernel
theorem clean26_38 : clear 26 mask26 4864 128 = true := by decide +kernel
theorem clean26_39 : clear 26 mask26 4992 128 = true := by decide +kernel
theorem clean26_40 : clear 26 mask26 5120 128 = true := by decide +kernel
theorem clean26_41 : clear 26 mask26 5248 128 = true := by decide +kernel
theorem clean26_42 : clear 26 mask26 5376 128 = true := by decide +kernel
theorem clean26_43 : clear 26 mask26 5504 128 = true := by decide +kernel
theorem clean26_44 : clear 26 mask26 5632 128 = true := by decide +kernel
theorem clean26_45 : clear 26 mask26 5760 128 = true := by decide +kernel

theorem bits26 : Table 26 3 mask26 := by
  refine table (a:=46) (t:=128) (by decide) (by decide) dict26 ?_
  intro j hj
  interval_cases j
  · exact clean26_0
  · exact clean26_1
  · exact clean26_2
  · exact clean26_3
  · exact clean26_4
  · exact clean26_5
  · exact clean26_6
  · exact clean26_7
  · exact clean26_8
  · exact clean26_9
  · exact clean26_10
  · exact clean26_11
  · exact clean26_12
  · exact clean26_13
  · exact clean26_14
  · exact clean26_15
  · exact clean26_16
  · exact clean26_17
  · exact clean26_18
  · exact clean26_19
  · exact clean26_20
  · exact clean26_21
  · exact clean26_22
  · exact clean26_23
  · exact clean26_24
  · exact clean26_25
  · exact clean26_26
  · exact clean26_27
  · exact clean26_28
  · exact clean26_29
  · exact clean26_30
  · exact clean26_31
  · exact clean26_32
  · exact clean26_33
  · exact clean26_34
  · exact clean26_35
  · exact clean26_36
  · exact clean26_37
  · exact clean26_38
  · exact clean26_39
  · exact clean26_40
  · exact clean26_41
  · exact clean26_42
  · exact clean26_43
  · exact clean26_44
  · exact clean26_45

def picks26 : List ℕ := [15689153, 14377383, 13183886, 13924833, 13319664, 11854178, 9897353, 9195176, 9534690, 8686911, 13511763, 11309103, 14274759, 16119080, 8895396, 9415865, 10982153, 16537901, 14281541, 11558738, 16270758, 13264398, 12219398, 9182030, 8960585, 10296068, 8843634, 11783276, 9256053, 8518395, 15405083, 16634465, 15042039, 10796826, 14805443, 12548649, 14173049, 9886704, 8591133, 15606290, 12480845, 14722583, 15055160, 14825813, 12487944, 14450219, 15156159, 14149878, 9517949, 9192185, 14305001, 9837798, 8438901, 15450995, 11560443, 11764325, 12346091, 14952980, 12413130, 12855726, 11249183, 14802855, 13218108, 8413413, 15047765, 13766181, 13664718, 12600599, 9860033, 14556068, 13388790, 8465273, 15995543, 9772344, 14031416, 11727081, 11429909, 11393225, 8536998, 12053826, 12191684, 9768443, 11240291, 16041090, 9679629, 14443686, 10544303, 15565226, 11018478, 16382784, 10771605, 11650511, 10179554, 8999933, 9560399, 10995170, 10572476, 16407615, 8731575, 15056910, 9304853, 10662423, 8913149, 13147574, 9320043, 10678316, 8907894, 9372794, 9705788, 12537953, 8755425, 11377986, 13777028, 11939520, 10129799, 8782761, 16457781, 10375628, 13536390, 8961773, 11388068, 12289796, 16630119, 15377115, 11360006, 13024118, 9777089, 10729128, 14853216, 12488069, 13579295, 9427959, 8419314, 14518820, 8754236, 14459589, 11530611, 15829293, 10526426, 14182215, 9185903, 12958779, 14822561, 12194930, 8807156, 11070651, 16025631, 13015793, 10589031, 14919744, 11845584, 13737590, 14018705, 8392371, 15345714, 11327456, 12231711, 12543489, 9661968, 16406033, 13694781, 8412461, 15528170, 16753514, 15259416, 11029790, 15691823, 8499824, 13839236, 10356126, 15130971, 14095731, 9622481, 11058251, 12425208, 10779806, 11045880, 13885739, 16411754, 9235028, 13519919, 12296730, 11264723, 9625805, 15351930, 10778198, 8541180, 15442074, 11633588, 14925216, 12195401, 14428391, 12994476, 10659266, 14824403, 14914899, 14914881, 8492604, 9514539, 10753005, 15405504, 11890256, 11536329, 12994940, 10656228, 15615410, 12111954, 8577060, 12261204, 12678864, 9754224, 14650458, 11050233, 13624854, 8747703, 13894553, 12082919, 16258341, 8805113, 10405448, 16194891, 11939304, 15240728, 14262161, 8571294, 12829431, 15890280, 9913730, 12238659, 12312911, 15995408, 14477583, 15213498, 10248929, 14920800, 16587039, 9153134, 13996271, 15147389, 13600673, 10505595, 12835923, 12044271, 10229541, 11759424, 12966896, 10018955, 16532693, 10325520, 11794949, 16651494, 11896256, 9325565, 16464776, 13777938, 11048391, 14868194, 15656040, 15796671, 13519361, 11698799, 12315014, 8859254, 9142383, 14950220, 12198438, 8678381, 9557375, 15314880, 11695500, 15554375, 11926824, 15061449, 16073280, 14592705, 9755534, 9864636, 16601313, 15436005]
theorem cover26 : covered 26 mask26 picks26 = true := by decide +kernel
theorem band26 (n : ℕ) (hl : 2^26 ≤ n) (hu : n < 2*2^26) (he : Even n) :
    Pair PrimePair 26 (n) (Nat.log 2 26-1) := by
  rw [show Nat.log 2 26-1 = 3 by decide]
  exact certified (by decide) bits26 cover26 hl hu he

end BinaryDictionary

#print axioms BinaryDictionary.dict26
#print axioms BinaryDictionary.clean26_0
#print axioms BinaryDictionary.clean26_1
#print axioms BinaryDictionary.clean26_2
#print axioms BinaryDictionary.clean26_3
#print axioms BinaryDictionary.clean26_4
#print axioms BinaryDictionary.clean26_5
#print axioms BinaryDictionary.clean26_6
#print axioms BinaryDictionary.clean26_7
#print axioms BinaryDictionary.clean26_8
#print axioms BinaryDictionary.clean26_9
#print axioms BinaryDictionary.clean26_10
#print axioms BinaryDictionary.clean26_11
#print axioms BinaryDictionary.clean26_12
#print axioms BinaryDictionary.clean26_13
#print axioms BinaryDictionary.clean26_14
#print axioms BinaryDictionary.clean26_15
#print axioms BinaryDictionary.clean26_16
#print axioms BinaryDictionary.clean26_17
#print axioms BinaryDictionary.clean26_18
#print axioms BinaryDictionary.clean26_19
#print axioms BinaryDictionary.clean26_20
#print axioms BinaryDictionary.clean26_21
#print axioms BinaryDictionary.clean26_22
#print axioms BinaryDictionary.clean26_23
#print axioms BinaryDictionary.clean26_24
#print axioms BinaryDictionary.clean26_25
#print axioms BinaryDictionary.clean26_26
#print axioms BinaryDictionary.clean26_27
#print axioms BinaryDictionary.clean26_28
#print axioms BinaryDictionary.clean26_29
#print axioms BinaryDictionary.clean26_30
#print axioms BinaryDictionary.clean26_31
#print axioms BinaryDictionary.clean26_32
#print axioms BinaryDictionary.clean26_33
#print axioms BinaryDictionary.clean26_34
#print axioms BinaryDictionary.clean26_35
#print axioms BinaryDictionary.clean26_36
#print axioms BinaryDictionary.clean26_37
#print axioms BinaryDictionary.clean26_38
#print axioms BinaryDictionary.clean26_39
#print axioms BinaryDictionary.clean26_40
#print axioms BinaryDictionary.clean26_41
#print axioms BinaryDictionary.clean26_42
#print axioms BinaryDictionary.clean26_43
#print axioms BinaryDictionary.clean26_44
#print axioms BinaryDictionary.clean26_45
#print axioms BinaryDictionary.bits26
#print axioms BinaryDictionary.cover26
#print axioms BinaryDictionary.band26
