import PBase
import Mathlib.Order.Interval.Finset.Nat

/-! Forty-seven rows for the two strict branches, checked by reduction. -/

namespace PrimeLaw

def factor (b : Bool) (n : ℕ) : ℕ :=
  if n % 2 = 0 then 1 else if b then 4 else 2

def table : List ℕ := [25, 27, 32, 49, 64, 81, 121, 125, 128, 169, 243, 256, 289, 343, 361, 512, 529, 625, 729, 841, 961, 1024, 1331, 1369, 1681, 1849, 2048, 2187, 2197, 2209, 2401, 2809, 3125, 3481, 3721, 4096, 4489, 4913, 5041, 5329, 6241, 6561, 6859, 6889, 7921, 8192, 9409]

def Hit (b : Bool) (n : ℕ) : Prop :=
  ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ q < r ∧ r + q = factor b n * n ∧ r - q < n

private theorem test25 (b : Bool) : Hit b 25 := by
  cases b
  · exact ⟨31, 19, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨53, 47, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test27 (b : Bool) : Hit b 27 := by
  cases b
  · exact ⟨31, 23, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨61, 47, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test32 (b : Bool) : Hit b 32 := by
  cases b
  · exact ⟨19, 13, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨19, 13, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test49 (b : Bool) : Hit b 49 := by
  cases b
  · exact ⟨61, 37, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨107, 89, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test64 (b : Bool) : Hit b 64 := by
  cases b
  · exact ⟨41, 23, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨41, 23, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test81 (b : Bool) : Hit b 81 := by
  cases b
  · exact ⟨83, 79, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨167, 157, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test121 (b : Bool) : Hit b 121 := by
  cases b
  · exact ⟨139, 103, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨251, 233, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test125 (b : Bool) : Hit b 125 := by
  cases b
  · exact ⟨137, 113, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨271, 229, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test128 (b : Bool) : Hit b 128 := by
  cases b
  · exact ⟨67, 61, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨67, 61, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test169 (b : Bool) : Hit b 169 := by
  cases b
  · exact ⟨181, 157, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨359, 317, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test243 (b : Bool) : Hit b 243 := by
  cases b
  · exact ⟨257, 229, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨509, 463, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test256 (b : Bool) : Hit b 256 := by
  cases b
  · exact ⟨149, 107, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨149, 107, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test289 (b : Bool) : Hit b 289 := by
  cases b
  · exact ⟨307, 271, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨587, 569, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test343 (b : Bool) : Hit b 343 := by
  cases b
  · exact ⟨349, 337, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨719, 653, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test361 (b : Bool) : Hit b 361 := by
  cases b
  · exact ⟨373, 349, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨743, 701, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test512 (b : Bool) : Hit b 512 := by
  cases b
  · exact ⟨271, 241, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨271, 241, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test529 (b : Bool) : Hit b 529 := by
  cases b
  · exact ⟨571, 487, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨1097, 1019, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test625 (b : Bool) : Hit b 625 := by
  cases b
  · exact ⟨631, 619, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨1277, 1223, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test729 (b : Bool) : Hit b 729 := by
  cases b
  · exact ⟨739, 719, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨1483, 1433, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test841 (b : Bool) : Hit b 841 := by
  cases b
  · exact ⟨853, 829, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨1697, 1667, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test961 (b : Bool) : Hit b 961 := by
  cases b
  · exact ⟨1039, 883, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨1931, 1913, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test1024 (b : Bool) : Hit b 1024 := by
  cases b
  · exact ⟨521, 503, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨521, 503, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test1331 (b : Bool) : Hit b 1331 := by
  cases b
  · exact ⟨1361, 1301, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨2677, 2647, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test1369 (b : Bool) : Hit b 1369 := by
  cases b
  · exact ⟨1447, 1291, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨2777, 2699, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test1681 (b : Bool) : Hit b 1681 := by
  cases b
  · exact ⟨1693, 1669, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨3467, 3257, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test1849 (b : Bool) : Hit b 1849 := by
  cases b
  · exact ⟨1867, 1831, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨3719, 3677, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test2048 (b : Bool) : Hit b 2048 := by
  cases b
  · exact ⟨1039, 1009, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨1039, 1009, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test2187 (b : Bool) : Hit b 2187 := by
  cases b
  · exact ⟨2213, 2161, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨4391, 4357, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test2197 (b : Bool) : Hit b 2197 := by
  cases b
  · exact ⟨2251, 2143, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨4397, 4391, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test2209 (b : Bool) : Hit b 2209 := by
  cases b
  · exact ⟨2239, 2179, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨4463, 4373, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test2401 (b : Bool) : Hit b 2401 := by
  cases b
  · exact ⟨2521, 2281, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨4817, 4787, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test2809 (b : Bool) : Hit b 2809 := by
  cases b
  · exact ⟨2851, 2767, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨5717, 5519, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test3125 (b : Bool) : Hit b 3125 := by
  cases b
  · exact ⟨3167, 3083, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨6271, 6229, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test3481 (b : Bool) : Hit b 3481 := by
  cases b
  · exact ⟨3499, 3463, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨6977, 6947, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test3721 (b : Bool) : Hit b 3721 := by
  cases b
  · exact ⟨3733, 3709, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨7451, 7433, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test4096 (b : Bool) : Hit b 4096 := by
  cases b
  · exact ⟨2069, 2027, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨2069, 2027, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test4489 (b : Bool) : Hit b 4489 := by
  cases b
  · exact ⟨4621, 4357, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨9137, 8819, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test4913 (b : Bool) : Hit b 4913 := by
  cases b
  · exact ⟨4937, 4889, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨9871, 9781, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test5041 (b : Bool) : Hit b 5041 := by
  cases b
  · exact ⟨5059, 5023, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨10103, 10061, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test5329 (b : Bool) : Hit b 5329 := by
  cases b
  · exact ⟨5431, 5227, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨10709, 10607, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test6241 (b : Bool) : Hit b 6241 := by
  cases b
  · exact ⟨6271, 6211, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨12491, 12473, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test6561 (b : Bool) : Hit b 6561 := by
  cases b
  · exact ⟨6569, 6553, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨13151, 13093, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test6859 (b : Bool) : Hit b 6859 := by
  cases b
  · exact ⟨7027, 6691, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨13757, 13679, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test6889 (b : Bool) : Hit b 6889 := by
  cases b
  · exact ⟨6907, 6871, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨13799, 13757, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test7921 (b : Bool) : Hit b 7921 := by
  cases b
  · exact ⟨7963, 7879, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨15881, 15803, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test8192 (b : Bool) : Hit b 8192 := by
  cases b
  · exact ⟨4099, 4093, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨4099, 4093, by norm_num, by norm_num, by decide, by decide, by decide⟩

private theorem test9409 (b : Bool) : Hit b 9409 := by
  cases b
  · exact ⟨9421, 9397, by norm_num, by norm_num, by decide, by decide, by decide⟩
  · exact ⟨18839, 18797, by norm_num, by norm_num, by decide, by decide, by decide⟩

theorem test (b : Bool) (n : ℕ) (h : n ∈ table) : Hit b n := by
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact test25 b
  · exact test27 b
  · exact test32 b
  · exact test49 b
  · exact test64 b
  · exact test81 b
  · exact test121 b
  · exact test125 b
  · exact test128 b
  · exact test169 b
  · exact test243 b
  · exact test256 b
  · exact test289 b
  · exact test343 b
  · exact test361 b
  · exact test512 b
  · exact test529 b
  · exact test625 b
  · exact test729 b
  · exact test841 b
  · exact test961 b
  · exact test1024 b
  · exact test1331 b
  · exact test1369 b
  · exact test1681 b
  · exact test1849 b
  · exact test2048 b
  · exact test2187 b
  · exact test2197 b
  · exact test2209 b
  · exact test2401 b
  · exact test2809 b
  · exact test3125 b
  · exact test3481 b
  · exact test3721 b
  · exact test4096 b
  · exact test4489 b
  · exact test4913 b
  · exact test5041 b
  · exact test5329 b
  · exact test6241 b
  · exact test6561 b
  · exact test6859 b
  · exact test6889 b
  · exact test7921 b
  · exact test8192 b
  · exact test9409 b

def ok (p e : ℕ) : Bool :=
  if 17 < p^e && p^e ≤ 10000 && decide (Nat.Prime p) then
    decide (p^e ∈ table)
  else true

set_option maxRecDepth 4096 in
theorem rows : (List.range 101).all (fun p =>
    (List.range 14).all (fun e => e < 2 || ok p e)) = true := by
  decide +kernel

theorem smallPair (b : Bool) (p e : ℕ) (hp : p.Prime) (he : 2 ≤ e)
    (hl : 17 < p^e) (hu : p^e ≤ 10000) :
    ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ q < r ∧
      r + q = factor b (p^e) * p^e ∧ r - q < p^e := by
  have p2 := hp.two_le
  have h₁ : p ≤ 100 := by
    by_contra! h
    have hs : 101 ^ 2 ≤ p^e := (Nat.pow_le_pow_left h 2).trans (Nat.pow_le_pow_right hp.pos he)
    omega
  have h₂ : e ≤ 13 := by
    by_contra! h
    have hs : 2 ^ 14 ≤ p^e := (Nat.pow_le_pow_left p2 14).trans (Nat.pow_le_pow_right hp.pos h)
    omega
  have t := List.all_eq_true.mp (List.all_eq_true.mp rows p (List.mem_range.mpr (by omega))) e
    (List.mem_range.mpr (by omega))
  apply test b (p^e)
  simpa [ok, hl, hu, hp, Nat.not_lt.mpr he] using t

end PrimeLaw
