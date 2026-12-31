import WdSeed
import WdGroups
import Mathlib.Tactic.IntervalCases

namespace BinaryDictionary

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def mask27 := wordMask 27 width 3 steps 8192
theorem rule27_0 : (mask27 &&& occurs 27 3 0 (27-3) == mask27) = true := by decide +kernel
theorem rule27_1 : (mask27 &&& occurs 27 3 1 (27-3) == mask27) = true := by decide +kernel
theorem rule27_2 : (mask27 &&& occurs 27 3 2 (27-3) == mask27) = true := by decide +kernel
theorem rule27_3 : (mask27 &&& occurs 27 3 3 (27-3) == mask27) = true := by decide +kernel
theorem rule27_4 : (mask27 &&& occurs 27 3 4 (27-3) == mask27) = true := by decide +kernel
theorem rule27_5 : (mask27 &&& occurs 27 3 5 (27-3) == mask27) = true := by decide +kernel
theorem rule27_6 : (mask27 &&& occurs 27 3 6 (27-3) == mask27) = true := by decide +kernel
theorem rule27_7 : (mask27 &&& occurs 27 3 7 (27-3) == mask27) = true := by decide +kernel

theorem rules27 : listed 27 3 mask27 = true := by
  refine listed_parts (by decide +kernel) (by decide +kernel) ?_
  intro w hw
  change w < 8 at hw
  interval_cases w
  · exact rule27_0
  · exact rule27_1
  · exact rule27_2
  · exact rule27_3
  · exact rule27_4
  · exact rule27_5
  · exact rule27_6
  · exact rule27_7
theorem clean27_0 : clear 27 mask27 0 128 = true := by decide +kernel
theorem clean27_1 : clear 27 mask27 128 128 = true := by decide +kernel
theorem clean27_2 : clear 27 mask27 256 128 = true := by decide +kernel
theorem clean27_3 : clear 27 mask27 384 128 = true := by decide +kernel
theorem clean27_4 : clear 27 mask27 512 128 = true := by decide +kernel
theorem clean27_5 : clear 27 mask27 640 128 = true := by decide +kernel
theorem clean27_6 : clear 27 mask27 768 128 = true := by decide +kernel
theorem clean27_7 : clear 27 mask27 896 128 = true := by decide +kernel
theorem clean27_8 : clear 27 mask27 1024 128 = true := by decide +kernel
theorem clean27_9 : clear 27 mask27 1152 128 = true := by decide +kernel
theorem clean27_10 : clear 27 mask27 1280 128 = true := by decide +kernel
theorem clean27_11 : clear 27 mask27 1408 128 = true := by decide +kernel
theorem clean27_12 : clear 27 mask27 1536 128 = true := by decide +kernel
theorem clean27_13 : clear 27 mask27 1664 128 = true := by decide +kernel
theorem clean27_14 : clear 27 mask27 1792 128 = true := by decide +kernel
theorem clean27_15 : clear 27 mask27 1920 128 = true := by decide +kernel
theorem clean27_16 : clear 27 mask27 2048 128 = true := by decide +kernel
theorem clean27_17 : clear 27 mask27 2176 128 = true := by decide +kernel
theorem clean27_18 : clear 27 mask27 2304 128 = true := by decide +kernel
theorem clean27_19 : clear 27 mask27 2432 128 = true := by decide +kernel
theorem clean27_20 : clear 27 mask27 2560 128 = true := by decide +kernel
theorem clean27_21 : clear 27 mask27 2688 128 = true := by decide +kernel
theorem clean27_22 : clear 27 mask27 2816 128 = true := by decide +kernel
theorem clean27_23 : clear 27 mask27 2944 128 = true := by decide +kernel
theorem clean27_24 : clear 27 mask27 3072 128 = true := by decide +kernel
theorem clean27_25 : clear 27 mask27 3200 128 = true := by decide +kernel
theorem clean27_26 : clear 27 mask27 3328 128 = true := by decide +kernel
theorem clean27_27 : clear 27 mask27 3456 128 = true := by decide +kernel
theorem clean27_28 : clear 27 mask27 3584 128 = true := by decide +kernel
theorem clean27_29 : clear 27 mask27 3712 128 = true := by decide +kernel
theorem clean27_30 : clear 27 mask27 3840 128 = true := by decide +kernel
theorem clean27_31 : clear 27 mask27 3968 128 = true := by decide +kernel
theorem clean27_32 : clear 27 mask27 4096 128 = true := by decide +kernel
theorem clean27_33 : clear 27 mask27 4224 128 = true := by decide +kernel
theorem clean27_34 : clear 27 mask27 4352 128 = true := by decide +kernel
theorem clean27_35 : clear 27 mask27 4480 128 = true := by decide +kernel
theorem clean27_36 : clear 27 mask27 4608 128 = true := by decide +kernel
theorem clean27_37 : clear 27 mask27 4736 128 = true := by decide +kernel
theorem clean27_38 : clear 27 mask27 4864 128 = true := by decide +kernel
theorem clean27_39 : clear 27 mask27 4992 128 = true := by decide +kernel
theorem clean27_40 : clear 27 mask27 5120 128 = true := by decide +kernel
theorem clean27_41 : clear 27 mask27 5248 128 = true := by decide +kernel
theorem clean27_42 : clear 27 mask27 5376 128 = true := by decide +kernel
theorem clean27_43 : clear 27 mask27 5504 128 = true := by decide +kernel
theorem clean27_44 : clear 27 mask27 5632 128 = true := by decide +kernel
theorem clean27_45 : clear 27 mask27 5760 128 = true := by decide +kernel
theorem clean27_46 : clear 27 mask27 5888 128 = true := by decide +kernel
theorem clean27_47 : clear 27 mask27 6016 128 = true := by decide +kernel
theorem clean27_48 : clear 27 mask27 6144 128 = true := by decide +kernel
theorem clean27_49 : clear 27 mask27 6272 128 = true := by decide +kernel
theorem clean27_50 : clear 27 mask27 6400 128 = true := by decide +kernel
theorem clean27_51 : clear 27 mask27 6528 128 = true := by decide +kernel
theorem clean27_52 : clear 27 mask27 6656 128 = true := by decide +kernel
theorem clean27_53 : clear 27 mask27 6784 128 = true := by decide +kernel
theorem clean27_54 : clear 27 mask27 6912 128 = true := by decide +kernel
theorem clean27_55 : clear 27 mask27 7040 128 = true := by decide +kernel
theorem clean27_56 : clear 27 mask27 7168 128 = true := by decide +kernel
theorem clean27_57 : clear 27 mask27 7296 128 = true := by decide +kernel
theorem clean27_58 : clear 27 mask27 7424 128 = true := by decide +kernel
theorem clean27_59 : clear 27 mask27 7552 128 = true := by decide +kernel
theorem clean27_60 : clear 27 mask27 7680 128 = true := by decide +kernel
theorem clean27_61 : clear 27 mask27 7808 128 = true := by decide +kernel
theorem clean27_62 : clear 27 mask27 7936 128 = true := by decide +kernel
theorem clean27_63 : clear 27 mask27 8064 128 = true := by decide +kernel

theorem bits27 : Table 27 3 mask27 := by
  refine table (a:=64) (t:=128) (by decide) (by decide) rules27 ?_
  intro j hj
  interval_cases j
  · exact clean27_0
  · exact clean27_1
  · exact clean27_2
  · exact clean27_3
  · exact clean27_4
  · exact clean27_5
  · exact clean27_6
  · exact clean27_7
  · exact clean27_8
  · exact clean27_9
  · exact clean27_10
  · exact clean27_11
  · exact clean27_12
  · exact clean27_13
  · exact clean27_14
  · exact clean27_15
  · exact clean27_16
  · exact clean27_17
  · exact clean27_18
  · exact clean27_19
  · exact clean27_20
  · exact clean27_21
  · exact clean27_22
  · exact clean27_23
  · exact clean27_24
  · exact clean27_25
  · exact clean27_26
  · exact clean27_27
  · exact clean27_28
  · exact clean27_29
  · exact clean27_30
  · exact clean27_31
  · exact clean27_32
  · exact clean27_33
  · exact clean27_34
  · exact clean27_35
  · exact clean27_36
  · exact clean27_37
  · exact clean27_38
  · exact clean27_39
  · exact clean27_40
  · exact clean27_41
  · exact clean27_42
  · exact clean27_43
  · exact clean27_44
  · exact clean27_45
  · exact clean27_46
  · exact clean27_47
  · exact clean27_48
  · exact clean27_49
  · exact clean27_50
  · exact clean27_51
  · exact clean27_52
  · exact clean27_53
  · exact clean27_54
  · exact clean27_55
  · exact clean27_56
  · exact clean27_57
  · exact clean27_58
  · exact clean27_59
  · exact clean27_60
  · exact clean27_61
  · exact clean27_62
  · exact clean27_63

def picks27 : List ℕ := [17100756, 25517456, 22165521, 31584093, 25107693, 28396188, 21191756, 18342851, 32032506, 25328235, 29001063, 18288059, 20534504, 26047770, 32256644, 26487696, 28959186, 30174636, 22845719, 19424391, 21708321, 29611638, 18906693, 29242443, 27293594, 28249698, 26271818, 31069334, 19950350, 24618083, 17156594, 19545210, 20650548, 28541541, 19200203, 20269043, 22134816, 17653755, 18257691, 30204983, 19714574, 25351284, 30201479, 32809238, 22115276, 23218658, 29205516, 29997666, 30565185, 18025230, 18278420, 26224865, 33496731, 32620826, 29050181, 29077034, 26045135, 20126955, 31462419, 24702851, 27274766, 27847833, 31443896, 20415005, 31968099, 31528148, 32035824, 33116816, 23640839, 20366805, 18220973, 16881264, 19847906, 19160549, 29571348, 20213373, 21881054, 24231480, 17250944, 26149995, 24410441, 17652380, 18502103, 30605940, 33491339, 27838451, 20599314, 31896459, 32259851, 30171896, 23976588, 21005210, 30029055, 20017169, 23078111, 29025318, 17716676, 24675191, 23646156, 25782521, 18213225, 32253485, 28685040, 29697501, 17485389, 29051168, 17150823, 23902145, 21884030, 32807889, 25610706, 33150476, 24255611, 24688263, 30792816, 17108429, 31900350, 32591628, 30060843, 19052735, 27250785, 17083773, 23581368, 18039275, 23655639, 30652995, 32637248, 17286599, 23654805, 25450989, 27651846, 21510693, 22551449, 19143950, 28804916, 19158524, 27211283, 22098735, 31795409, 18334700, 31075526, 30138393, 30366476, 16966655, 27640878, 30237563, 21854999, 23615433, 25543224, 21338010, 21074409, 26382579, 18357015, 19692275, 33087156, 26779565, 26926629, 27560190, 18325190, 27350468, 31038648, 33220620, 31542051, 26381025, 32959631, 24257378, 30963779, 31503233, 17788388, 29536704, 20353145, 18295076, 29835738, 31551885, 21123566, 30424631, 18782334, 28519608, 30898544, 19287633, 18532263, 26722694, 32559608, 30085304, 25069938, 20874050, 25217465, 27824124, 26135718, 21029328, 27293888, 23428440, 23362688, 21638903, 33077468, 30743120, 32078099, 20718776, 28078350, 25700253, 20935013, 26498879, 25262676, 32293590, 21110418, 27101759, 29421410, 24482756, 33315645, 25533333, 21893570, 30238259, 23842200, 24203696, 24156059, 25945514, 17309166, 21003915, 28934430, 33220121, 27753011, 32638340, 17333843, 21612113, 25000584, 29325764, 25652564, 18592665, 27321368, 30957116, 32490138, 29719589, 29082206, 22984764, 27713763, 23917424, 21704568, 18566654, 21155435, 19887669, 22299704, 31097469, 29274146, 32868980, 30517683, 20162738, 23641784, 19037516, 22382019, 20902275, 22873095, 22515686, 18291308, 19489763, 32516244, 32280885, 20811540, 30320184, 30131880, 19997150, 20683299, 25326324, 33153324, 26332530, 27790881, 25213101, 27394928, 20009358, 17362014, 26672994, 28230473, 18779361, 22667580, 22600953, 29801169, 27727340, 26080698, 27003225, 21372489, 29829459, 23304771, 29624834, 20549799, 24577446, 19643510, 19091259, 18822453]

def zone27_0 : ℕ := zoneMask 27 mask27 picks27 0 40
theorem piece27_0 : Group 27 mask27 zone27_0 :=
  groupPiece ((picks27.drop 0).take 40) (by decide +kernel)

def zone27_1 : ℕ := zoneMask 27 mask27 picks27 40 40
theorem piece27_1 : Group 27 mask27 zone27_1 :=
  groupPiece ((picks27.drop 40).take 40) (by decide +kernel)

def zone27_2 : ℕ := zoneMask 27 mask27 picks27 80 40
theorem piece27_2 : Group 27 mask27 zone27_2 :=
  groupPiece ((picks27.drop 80).take 40) (by decide +kernel)

def zone27_3 : ℕ := zoneMask 27 mask27 picks27 120 40
theorem piece27_3 : Group 27 mask27 zone27_3 :=
  groupPiece ((picks27.drop 120).take 40) (by decide +kernel)

def zone27_4 : ℕ := zoneMask 27 mask27 picks27 160 40
theorem piece27_4 : Group 27 mask27 zone27_4 :=
  groupPiece ((picks27.drop 160).take 40) (by decide +kernel)

def zone27_5 : ℕ := zoneMask 27 mask27 picks27 200 40
theorem piece27_5 : Group 27 mask27 zone27_5 :=
  groupPiece ((picks27.drop 200).take 40) (by decide +kernel)

def zone27_6 : ℕ := zoneMask 27 mask27 picks27 240 40
theorem piece27_6 : Group 27 mask27 zone27_6 :=
  groupPiece ((picks27.drop 240).take 40) (by decide +kernel)

def zone27_7 : ℕ := zoneMask 27 mask27 picks27 280 40
theorem piece27_7 : Group 27 mask27 zone27_7 :=
  groupPiece ((picks27.drop 280).take 40) (by decide +kernel)

theorem full27 : ∃ is, covered 27 mask27 is = true :=
  groupDone (groupJoin (groupJoin (groupJoin (groupJoin (groupJoin (groupJoin (groupJoin (piece27_0) piece27_1) piece27_2) piece27_3) piece27_4) piece27_5) piece27_6) piece27_7) (by decide +kernel)
theorem band27 (n : ℕ) (hl : 2^27 ≤ n) (hu : n < 2*2^27) (he : Even n) :
    Pair PrimePair 27 (n) (Nat.log 2 27-1) := by
  rw [show Nat.log 2 27-1 = 3 by decide]
  obtain ⟨_,hc⟩ := full27
  exact certified (by decide) bits27 hc hl hu he

end BinaryDictionary

#print axioms BinaryDictionary.rule27_0
#print axioms BinaryDictionary.rule27_1
#print axioms BinaryDictionary.rule27_2
#print axioms BinaryDictionary.rule27_3
#print axioms BinaryDictionary.rule27_4
#print axioms BinaryDictionary.rule27_5
#print axioms BinaryDictionary.rule27_6
#print axioms BinaryDictionary.rule27_7
#print axioms BinaryDictionary.rules27
#print axioms BinaryDictionary.clean27_0
#print axioms BinaryDictionary.clean27_1
#print axioms BinaryDictionary.clean27_2
#print axioms BinaryDictionary.clean27_3
#print axioms BinaryDictionary.clean27_4
#print axioms BinaryDictionary.clean27_5
#print axioms BinaryDictionary.clean27_6
#print axioms BinaryDictionary.clean27_7
#print axioms BinaryDictionary.clean27_8
#print axioms BinaryDictionary.clean27_9
#print axioms BinaryDictionary.clean27_10
#print axioms BinaryDictionary.clean27_11
#print axioms BinaryDictionary.clean27_12
#print axioms BinaryDictionary.clean27_13
#print axioms BinaryDictionary.clean27_14
#print axioms BinaryDictionary.clean27_15
#print axioms BinaryDictionary.clean27_16
#print axioms BinaryDictionary.clean27_17
#print axioms BinaryDictionary.clean27_18
#print axioms BinaryDictionary.clean27_19
#print axioms BinaryDictionary.clean27_20
#print axioms BinaryDictionary.clean27_21
#print axioms BinaryDictionary.clean27_22
#print axioms BinaryDictionary.clean27_23
#print axioms BinaryDictionary.clean27_24
#print axioms BinaryDictionary.clean27_25
#print axioms BinaryDictionary.clean27_26
#print axioms BinaryDictionary.clean27_27
#print axioms BinaryDictionary.clean27_28
#print axioms BinaryDictionary.clean27_29
#print axioms BinaryDictionary.clean27_30
#print axioms BinaryDictionary.clean27_31
#print axioms BinaryDictionary.clean27_32
#print axioms BinaryDictionary.clean27_33
#print axioms BinaryDictionary.clean27_34
#print axioms BinaryDictionary.clean27_35
#print axioms BinaryDictionary.clean27_36
#print axioms BinaryDictionary.clean27_37
#print axioms BinaryDictionary.clean27_38
#print axioms BinaryDictionary.clean27_39
#print axioms BinaryDictionary.clean27_40
#print axioms BinaryDictionary.clean27_41
#print axioms BinaryDictionary.clean27_42
#print axioms BinaryDictionary.clean27_43
#print axioms BinaryDictionary.clean27_44
#print axioms BinaryDictionary.clean27_45
#print axioms BinaryDictionary.clean27_46
#print axioms BinaryDictionary.clean27_47
#print axioms BinaryDictionary.clean27_48
#print axioms BinaryDictionary.clean27_49
#print axioms BinaryDictionary.clean27_50
#print axioms BinaryDictionary.clean27_51
#print axioms BinaryDictionary.clean27_52
#print axioms BinaryDictionary.clean27_53
#print axioms BinaryDictionary.clean27_54
#print axioms BinaryDictionary.clean27_55
#print axioms BinaryDictionary.clean27_56
#print axioms BinaryDictionary.clean27_57
#print axioms BinaryDictionary.clean27_58
#print axioms BinaryDictionary.clean27_59
#print axioms BinaryDictionary.clean27_60
#print axioms BinaryDictionary.clean27_61
#print axioms BinaryDictionary.clean27_62
#print axioms BinaryDictionary.clean27_63
#print axioms BinaryDictionary.bits27
#print axioms BinaryDictionary.piece27_0
#print axioms BinaryDictionary.piece27_1
#print axioms BinaryDictionary.piece27_2
#print axioms BinaryDictionary.piece27_3
#print axioms BinaryDictionary.piece27_4
#print axioms BinaryDictionary.piece27_5
#print axioms BinaryDictionary.piece27_6
#print axioms BinaryDictionary.piece27_7
#print axioms BinaryDictionary.full27
#print axioms BinaryDictionary.band27
