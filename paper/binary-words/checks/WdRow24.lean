import WdSeed
import WdCover
import Mathlib.Tactic.IntervalCases

namespace BinaryDictionary

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def mask24 := wordMask 24 width 3 steps 2944
theorem dict24 : listed 24 3 mask24 = true := by decide +kernel
theorem clean24_0 : clear 24 mask24 0 128 = true := by decide +kernel
theorem clean24_1 : clear 24 mask24 128 128 = true := by decide +kernel
theorem clean24_2 : clear 24 mask24 256 128 = true := by decide +kernel
theorem clean24_3 : clear 24 mask24 384 128 = true := by decide +kernel
theorem clean24_4 : clear 24 mask24 512 128 = true := by decide +kernel
theorem clean24_5 : clear 24 mask24 640 128 = true := by decide +kernel
theorem clean24_6 : clear 24 mask24 768 128 = true := by decide +kernel
theorem clean24_7 : clear 24 mask24 896 128 = true := by decide +kernel
theorem clean24_8 : clear 24 mask24 1024 128 = true := by decide +kernel
theorem clean24_9 : clear 24 mask24 1152 128 = true := by decide +kernel
theorem clean24_10 : clear 24 mask24 1280 128 = true := by decide +kernel
theorem clean24_11 : clear 24 mask24 1408 128 = true := by decide +kernel
theorem clean24_12 : clear 24 mask24 1536 128 = true := by decide +kernel
theorem clean24_13 : clear 24 mask24 1664 128 = true := by decide +kernel
theorem clean24_14 : clear 24 mask24 1792 128 = true := by decide +kernel
theorem clean24_15 : clear 24 mask24 1920 128 = true := by decide +kernel
theorem clean24_16 : clear 24 mask24 2048 128 = true := by decide +kernel
theorem clean24_17 : clear 24 mask24 2176 128 = true := by decide +kernel
theorem clean24_18 : clear 24 mask24 2304 128 = true := by decide +kernel
theorem clean24_19 : clear 24 mask24 2432 128 = true := by decide +kernel
theorem clean24_20 : clear 24 mask24 2560 128 = true := by decide +kernel
theorem clean24_21 : clear 24 mask24 2688 128 = true := by decide +kernel
theorem clean24_22 : clear 24 mask24 2816 128 = true := by decide +kernel

theorem bits24 : Table 24 3 mask24 := by
  refine table (a:=23) (t:=128) (by decide) (by decide) dict24 ?_
  intro j hj
  interval_cases j
  · exact clean24_0
  · exact clean24_1
  · exact clean24_2
  · exact clean24_3
  · exact clean24_4
  · exact clean24_5
  · exact clean24_6
  · exact clean24_7
  · exact clean24_8
  · exact clean24_9
  · exact clean24_10
  · exact clean24_11
  · exact clean24_12
  · exact clean24_13
  · exact clean24_14
  · exact clean24_15
  · exact clean24_16
  · exact clean24_17
  · exact clean24_18
  · exact clean24_19
  · exact clean24_20
  · exact clean24_21
  · exact clean24_22

def picks24 : List ℕ := [3523259, 2223576, 2148068, 2515836, 3636624, 3411513, 2459430, 2863428, 3088740, 3938901, 2144624, 2341638, 3766310, 3856920, 3164511, 3545400, 3663974, 3041049, 2276925, 2982266, 4185195, 3287958, 3434510, 3202355, 2289494, 2158805, 2991330, 2787794, 2531823, 2768075, 2383191, 2360279, 2357154, 2652036, 2792390, 2332574, 3658758, 2872338, 2412386, 3349988, 4144709, 2871800, 3504675, 2830710, 3697971, 3974469, 3016196, 3645551, 2989455, 3810629, 2223719, 2205531, 4081008, 3967880, 2830919, 3563298, 3924699, 3824898, 2744474, 3523064, 3250080, 4103055, 2635758, 3597843, 2150040, 2144528, 3626259, 3084765, 3993911, 2941098, 3520355, 2649200, 3655014, 4053765, 3962540, 2351286, 2303348, 3871473, 3550329, 3253881, 2897630, 3926270, 3202850, 2194950, 2894679, 2257526, 2371223, 4111410, 3313389, 2482604, 2661848, 3891284, 3336579, 3480008, 2153759, 3763253, 2914113, 3873800, 3819641, 4031700, 3107715, 2905758, 2295525, 3034229, 4182410, 3869279, 2778068, 2184189, 3393179, 3018611, 2126441, 2925095, 3103265, 2353415, 3022199, 2320133, 3779868, 3389768, 3445223, 3373631, 2201246, 3303336, 3915153, 3836589, 2150379, 2480226, 3184974, 3838500, 3295035, 3621888, 2428518, 3446456, 3934883, 4134645, 3704688, 3945534, 2961033, 3717368, 3768741, 3476025, 3388568, 2331293, 3442791, 3589469, 3081944, 3027795, 2533176, 2383740, 3938888, 3853599, 3637319, 3117450, 2884508, 2675390, 3729528, 3427335, 3854439, 3729809, 2878493, 3815331, 2450471, 2882501, 4134783, 4021794, 3248471, 2312655, 3405800, 3046050, 3129845, 3573701, 2193135, 2301875, 3553470, 2689790, 2936739, 2648471, 3764366, 3631646, 3809933, 3334890, 3470256, 3731375, 3757598, 2795640, 2554985, 3869175, 3296736, 2944449, 2111621, 2440991, 3371354, 2846769, 3036938, 2278326, 3359678, 3009336, 4018251, 4003008, 3817028, 2767196, 2508990, 4186470, 2480888, 4150440, 3777344, 3032915, 2420679, 3715605, 2298141, 3932235, 2448800, 2595909, 3825206, 3690356, 3771314, 4031180, 2999604, 3447239, 3771326, 3236855, 3303054, 3787818, 2898156, 2427849, 3258501, 2442876, 3005706, 2552186, 3337605, 3655301, 3908213, 2584734, 2491124, 3102470, 3114894, 3916884, 2220741, 2182359, 3430910, 3627533, 3066884, 3510239, 2278799, 2374835, 4113068, 2453003, 3417590, 4114703, 3399738, 3324699, 2200206, 3834233, 3588828, 3701466, 2549279, 2971763, 2954831]
theorem cover24 : covered 24 mask24 picks24 = true := by decide +kernel
theorem band24 (n : ℕ) (hl : 2^24 ≤ n) (hu : n < 2*2^24) (he : Even n) :
    Pair PrimePair 24 (n) (Nat.log 2 24-1) := by
  rw [show Nat.log 2 24-1 = 3 by decide]
  exact certified (by decide) bits24 cover24 hl hu he

end BinaryDictionary

#print axioms BinaryDictionary.dict24
#print axioms BinaryDictionary.clean24_0
#print axioms BinaryDictionary.clean24_1
#print axioms BinaryDictionary.clean24_2
#print axioms BinaryDictionary.clean24_3
#print axioms BinaryDictionary.clean24_4
#print axioms BinaryDictionary.clean24_5
#print axioms BinaryDictionary.clean24_6
#print axioms BinaryDictionary.clean24_7
#print axioms BinaryDictionary.clean24_8
#print axioms BinaryDictionary.clean24_9
#print axioms BinaryDictionary.clean24_10
#print axioms BinaryDictionary.clean24_11
#print axioms BinaryDictionary.clean24_12
#print axioms BinaryDictionary.clean24_13
#print axioms BinaryDictionary.clean24_14
#print axioms BinaryDictionary.clean24_15
#print axioms BinaryDictionary.clean24_16
#print axioms BinaryDictionary.clean24_17
#print axioms BinaryDictionary.clean24_18
#print axioms BinaryDictionary.clean24_19
#print axioms BinaryDictionary.clean24_20
#print axioms BinaryDictionary.clean24_21
#print axioms BinaryDictionary.clean24_22
#print axioms BinaryDictionary.bits24
#print axioms BinaryDictionary.cover24
#print axioms BinaryDictionary.band24
