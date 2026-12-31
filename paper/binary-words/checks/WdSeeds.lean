import WdSeed
import Mathlib.Tactic.IntervalCases

namespace BinaryDictionary

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def mask20 := wordMask 20 width 3 steps 768
theorem dict20 : listed 20 3 mask20 = true := by decide +kernel
theorem clean20_0 : clear 20 mask20 0 128 = true := by decide +kernel
theorem clean20_1 : clear 20 mask20 128 128 = true := by decide +kernel
theorem clean20_2 : clear 20 mask20 256 128 = true := by decide +kernel
theorem clean20_3 : clear 20 mask20 384 128 = true := by decide +kernel
theorem clean20_4 : clear 20 mask20 512 128 = true := by decide +kernel
theorem clean20_5 : clear 20 mask20 640 128 = true := by decide +kernel

theorem bits20 : Table 20 3 mask20 := by
  refine table (a:=6) (t:=128) (by decide) (by decide) dict20 ?_
  intro j hj
  interval_cases j
  · exact clean20_0
  · exact clean20_1
  · exact clean20_2
  · exact clean20_3
  · exact clean20_4
  · exact clean20_5


def mask21 := wordMask 21 width 3 steps 1024
theorem dict21 : listed 21 3 mask21 = true := by decide +kernel
theorem clean21_0 : clear 21 mask21 0 128 = true := by decide +kernel
theorem clean21_1 : clear 21 mask21 128 128 = true := by decide +kernel
theorem clean21_2 : clear 21 mask21 256 128 = true := by decide +kernel
theorem clean21_3 : clear 21 mask21 384 128 = true := by decide +kernel
theorem clean21_4 : clear 21 mask21 512 128 = true := by decide +kernel
theorem clean21_5 : clear 21 mask21 640 128 = true := by decide +kernel
theorem clean21_6 : clear 21 mask21 768 128 = true := by decide +kernel
theorem clean21_7 : clear 21 mask21 896 128 = true := by decide +kernel

theorem bits21 : Table 21 3 mask21 := by
  refine table (a:=8) (t:=128) (by decide) (by decide) dict21 ?_
  intro j hj
  interval_cases j
  · exact clean21_0
  · exact clean21_1
  · exact clean21_2
  · exact clean21_3
  · exact clean21_4
  · exact clean21_5
  · exact clean21_6
  · exact clean21_7


def mask22 := wordMask 22 width 3 steps 1536
theorem dict22 : listed 22 3 mask22 = true := by decide +kernel
theorem clean22_0 : clear 22 mask22 0 128 = true := by decide +kernel
theorem clean22_1 : clear 22 mask22 128 128 = true := by decide +kernel
theorem clean22_2 : clear 22 mask22 256 128 = true := by decide +kernel
theorem clean22_3 : clear 22 mask22 384 128 = true := by decide +kernel
theorem clean22_4 : clear 22 mask22 512 128 = true := by decide +kernel
theorem clean22_5 : clear 22 mask22 640 128 = true := by decide +kernel
theorem clean22_6 : clear 22 mask22 768 128 = true := by decide +kernel
theorem clean22_7 : clear 22 mask22 896 128 = true := by decide +kernel
theorem clean22_8 : clear 22 mask22 1024 128 = true := by decide +kernel
theorem clean22_9 : clear 22 mask22 1152 128 = true := by decide +kernel
theorem clean22_10 : clear 22 mask22 1280 128 = true := by decide +kernel
theorem clean22_11 : clear 22 mask22 1408 128 = true := by decide +kernel

theorem bits22 : Table 22 3 mask22 := by
  refine table (a:=12) (t:=128) (by decide) (by decide) dict22 ?_
  intro j hj
  interval_cases j
  · exact clean22_0
  · exact clean22_1
  · exact clean22_2
  · exact clean22_3
  · exact clean22_4
  · exact clean22_5
  · exact clean22_6
  · exact clean22_7
  · exact clean22_8
  · exact clean22_9
  · exact clean22_10
  · exact clean22_11


def mask23 := wordMask 23 width 3 steps 2048
theorem dict23 : listed 23 3 mask23 = true := by decide +kernel
theorem clean23_0 : clear 23 mask23 0 128 = true := by decide +kernel
theorem clean23_1 : clear 23 mask23 128 128 = true := by decide +kernel
theorem clean23_2 : clear 23 mask23 256 128 = true := by decide +kernel
theorem clean23_3 : clear 23 mask23 384 128 = true := by decide +kernel
theorem clean23_4 : clear 23 mask23 512 128 = true := by decide +kernel
theorem clean23_5 : clear 23 mask23 640 128 = true := by decide +kernel
theorem clean23_6 : clear 23 mask23 768 128 = true := by decide +kernel
theorem clean23_7 : clear 23 mask23 896 128 = true := by decide +kernel
theorem clean23_8 : clear 23 mask23 1024 128 = true := by decide +kernel
theorem clean23_9 : clear 23 mask23 1152 128 = true := by decide +kernel
theorem clean23_10 : clear 23 mask23 1280 128 = true := by decide +kernel
theorem clean23_11 : clear 23 mask23 1408 128 = true := by decide +kernel
theorem clean23_12 : clear 23 mask23 1536 128 = true := by decide +kernel
theorem clean23_13 : clear 23 mask23 1664 128 = true := by decide +kernel
theorem clean23_14 : clear 23 mask23 1792 128 = true := by decide +kernel
theorem clean23_15 : clear 23 mask23 1920 128 = true := by decide +kernel

theorem bits23 : Table 23 3 mask23 := by
  refine table (a:=16) (t:=128) (by decide) (by decide) dict23 ?_
  intro j hj
  interval_cases j
  · exact clean23_0
  · exact clean23_1
  · exact clean23_2
  · exact clean23_3
  · exact clean23_4
  · exact clean23_5
  · exact clean23_6
  · exact clean23_7
  · exact clean23_8
  · exact clean23_9
  · exact clean23_10
  · exact clean23_11
  · exact clean23_12
  · exact clean23_13
  · exact clean23_14
  · exact clean23_15

end BinaryDictionary

#print axioms BinaryDictionary.dict20
#print axioms BinaryDictionary.clean20_0
#print axioms BinaryDictionary.clean20_1
#print axioms BinaryDictionary.clean20_2
#print axioms BinaryDictionary.clean20_3
#print axioms BinaryDictionary.clean20_4
#print axioms BinaryDictionary.clean20_5
#print axioms BinaryDictionary.bits20
#print axioms BinaryDictionary.dict21
#print axioms BinaryDictionary.clean21_0
#print axioms BinaryDictionary.clean21_1
#print axioms BinaryDictionary.clean21_2
#print axioms BinaryDictionary.clean21_3
#print axioms BinaryDictionary.clean21_4
#print axioms BinaryDictionary.clean21_5
#print axioms BinaryDictionary.clean21_6
#print axioms BinaryDictionary.clean21_7
#print axioms BinaryDictionary.bits21
#print axioms BinaryDictionary.dict22
#print axioms BinaryDictionary.clean22_0
#print axioms BinaryDictionary.clean22_1
#print axioms BinaryDictionary.clean22_2
#print axioms BinaryDictionary.clean22_3
#print axioms BinaryDictionary.clean22_4
#print axioms BinaryDictionary.clean22_5
#print axioms BinaryDictionary.clean22_6
#print axioms BinaryDictionary.clean22_7
#print axioms BinaryDictionary.clean22_8
#print axioms BinaryDictionary.clean22_9
#print axioms BinaryDictionary.clean22_10
#print axioms BinaryDictionary.clean22_11
#print axioms BinaryDictionary.bits22
#print axioms BinaryDictionary.dict23
#print axioms BinaryDictionary.clean23_0
#print axioms BinaryDictionary.clean23_1
#print axioms BinaryDictionary.clean23_2
#print axioms BinaryDictionary.clean23_3
#print axioms BinaryDictionary.clean23_4
#print axioms BinaryDictionary.clean23_5
#print axioms BinaryDictionary.clean23_6
#print axioms BinaryDictionary.clean23_7
#print axioms BinaryDictionary.clean23_8
#print axioms BinaryDictionary.clean23_9
#print axioms BinaryDictionary.clean23_10
#print axioms BinaryDictionary.clean23_11
#print axioms BinaryDictionary.clean23_12
#print axioms BinaryDictionary.clean23_13
#print axioms BinaryDictionary.clean23_14
#print axioms BinaryDictionary.clean23_15
#print axioms BinaryDictionary.bits23
