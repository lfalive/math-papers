import RepairPrime

namespace RecurrentBasis.Repair

open Filter Finset
open scoped Classical

def primePairs (n : ℕ) : ℕ := ((Icc 1 n).filter fun p => p.Prime ∧ (n-p).Prime).card

def DyadicFew (c u : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
    (((Icc X (2*X)).filter fun n =>
      Even n ∧ (primePairs n : ℝ) < c * (n:ℝ) / Real.log n ^ 2).card : ℝ) ≤ C * (X:ℝ)^u

variable {n p : ℕ} {c u s : ℝ}

lemma pair_bound (hn : 6 ≤ n) (he : Even n) :
    primePairs n ≤ 2*(Wide.rows primes n).card := by
  let R := Wide.rows primes n
  have sub : ((Icc 1 n).filter fun p => p.Prime ∧ (n-p).Prime) ⊆
      R ∪ R.image fun p => n-p := by
    intro p hp
    obtain ⟨ht,ha,hb⟩ := mem_filter.mp hp
    have hle := (mem_Icc.mp ht).2
    have hh := Nat.even_iff.mp he
    have ho := ha.eq_two_or_odd
    have ho' := hb.eq_two_or_odd
    have hap : p ∈ primes := ⟨ha, Nat.odd_iff.mpr (by omega)⟩
    have hbp : n-p ∈ primes := ⟨hb,Nat.odd_iff.mpr (by omega)⟩
    rcases le_total p (n-p) with h|h
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),hap,hbp,h⟩))
    apply mem_union.mpr
    right
    refine mem_image.mpr ⟨n-p,?_,by omega⟩
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),hbp,?_,?_⟩
    · rwa [Nat.sub_sub_self hle]
    omega
  rw [two_mul]
  exact ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add le_rfl card_image_le)

lemma ordered_weak (hn : 6 ≤ n) (hw : n ∈ weak primes (c/2)) :
    Even n ∧ (primePairs n:ℝ) < c*(n:ℝ)/Real.log n ^ 2 := by
  obtain ⟨he,hh⟩ := hw
  have hpos := Real.log_pos (show (1:ℝ) < n by exact_mod_cast (show 1 < n by omega))
  refine ⟨he,(lt_div_iff₀ (sq_pos_of_pos hpos)).mpr ?_⟩
  have hb : (primePairs n:ℝ) ≤ 2*((Wide.rows primes n).card:ℝ) :=
    by exact_mod_cast pair_bound hn he
  have hu := mul_le_mul_of_nonneg_right hb (sq_nonneg (Real.log n))
  unfold Regular at hh
  linarith

lemma sum_weak (hu : 0 < u) (hf : DyadicFew c u) (d : ℝ) (hd : 0 < d) :
    Few primes (c/2) (d+u) := by
  obtain ⟨C,hC,h⟩ := hf
  let S (j : ℕ) :=
    if 3 ≤ j then (Icc (2^j) (2*2^j)).filter fun n : ℕ =>
      Even n ∧ (primePairs n:ℝ) < c*(n:ℝ)/Real.log n ^ 2 else ∅
  have cover (X : ℕ) : upto (weak primes (c/2)) X ⊆
      range 8 ∪ (range (band X+1)).biUnion S := by
    intro n hn
    obtain ⟨hle,hw⟩ := mem_filter.mp hn
    have hnx := Nat.le_of_lt_succ (mem_range.mp hle)
    by_cases hs : n < 8
    · exact mem_union.mpr (.inl (mem_range.mpr hs))
    have hh : 3 ≤ band n := by
      have h3 := band_mono (show 2^3 ≤ n by omega)
      rwa [band_pow] at h3
    apply mem_union.mpr
    right
    refine mem_biUnion.mpr ⟨band n,mem_range.mpr (Nat.lt_succ_of_le (band_mono hnx)),?_⟩
    unfold S
    rw [ite_eq_left hh]
    have hi := band_hi n
    rw [pow_succ] at hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨band_lo (by omega),by omega⟩,ordered_weak (by omega) hw⟩
  have bound (X : ℕ) (hX : 1 ≤ X) :
      (amount (weak primes (c/2)) X : ℝ) ≤ 8 + (band X+1:ℕ) * (C*(X:ℝ)^u) := by
    let m := ⌊C*(X:ℝ)^u⌋₊
    have each (j : ℕ) (hj : j ∈ range (band X+1)) : (S j).card ≤ m := by
      unfold S
      split
      · rename_i hl
        have hi := Nat.le_of_lt_succ (mem_range.mp hj)
        have hp := (Nat.pow_le_pow_right (n := 2) (by decide) hi).trans (band_lo hX)
        have hj' : j < 2^j := Nat.lt_pow_self (by decide)
        apply Nat.le_floor
        exact (h _ (by omega : 3 ≤ 2^j)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp) hu.le) hC.le)
      simp
    have hsz := (card_le_card (cover X)).trans (card_union_le _ _)
    have hsz' := hsz.trans (Nat.add_le_add_left (Cube.manyUnion _ S m each) _)
    rw [card_range,card_range] at hsz'
    have hb : amount (weak primes (c/2)) X ≤ 8 + (band X+1)*m := hsz'
    calc
      _ ≤ (8:ℝ) + (band X+1:ℕ)*(m:ℝ) := by exact_mod_cast hb
      _ ≤ _ := by
        apply add_le_add_right
        exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)
  have hr : Rate id (fun n => band n+1) d :=
    (Rate.log hd).add ((Rate.const id 1).lift hd.le tendsto_id)
  obtain ⟨B,hB,hb⟩ := hr
  refine ⟨8+B*C,by positivity,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1] with n hh hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h8 := Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n:ℝ)) (add_pos hd hu).le
  apply (bound n hn).trans
  calc
    _ ≤ 8*(n:ℝ)^(d+u) + (B*(n:ℝ)^d)*(C*(n:ℝ)^u) :=
      add_le_add (by linarith) (mul_le_mul_of_nonneg_right hh (by positivity))
    _ = _ := by rw [id_eq,Real.rpow_add hn']; ring

#print axioms pair_bound
#print axioms ordered_weak
#print axioms sum_weak

end RecurrentBasis.Repair
