import OpLinear

/-! The projection onto the cumulative bounds for point masses at most 1/k. -/
namespace OptimalShift
open Finset
noncomputable section

def clamp (lo hi x : ℝ) := max lo (min hi x)
def aim (n : ℕ) (k : ℝ) (i : ℕ) : ℝ :=
  clamp (1 - ((n-i:ℕ):ℝ)/k) (((i+1:ℕ):ℝ)/k) (1/2)
def minbias (n : ℕ) (k : ℝ) (i : ℕ) := aim n k i - 1/2
def atoms (F : ℕ → ℝ) (i : ℕ) := F i - if i=0 then 0 else F (i-1)

variable {n i : ℕ} {k : ℝ} {w : ℕ → ℝ}

theorem project {a b x t : ℝ} (hx : a ≤ x) (hy : x ≤ b) :
    (x-clamp a b t)^2 + (clamp a b t-t)^2 ≤ (x-t)^2 := by
  unfold clamp
  rcases le_total t a with h|h
  · rw [max_eq_left ((min_le_right b t).trans h)]
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h)]
  rcases le_total b t with e|e
  · rw [min_eq_left e,max_eq_right (hx.trans hy)]
    linarith only [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr e)]
  rw [min_eq_right e,max_eq_right h,sub_self,zero_pow (by decide : (2:ℕ)≠0),add_zero]

theorem atom_cdf (F : ℕ → ℝ) (i : ℕ) : cdf (atoms F) i = F i := by
  induction i with
  | zero => simp [cdf,atoms]
  | succ i ih =>
    rw [cdf,sum_range_succ,←cdf,ih,atoms,ite_eq_right (Nat.succ_ne_zero i)]
    simp

theorem aim_end (n : ℕ) (k : ℝ) : cdf (atoms (aim n k)) n = 1 := by
  rw [atom_cdf,aim,clamp,Nat.sub_self,Nat.cast_zero,zero_div,sub_zero]
  rw [max_eq_left ((min_le_right ..).trans (by norm_num : (1:ℝ)/2≤1))]

theorem aim_cap (hn : k ≤ n+1) (hk : 0 < k) (hi : i ≤ n) :
    0 ≤ atoms (aim n k) i ∧ atoms (aim n k) i ≤ 1/k := by
  have h : 1 ≤ ((n:ℝ)+1)/k := (one_le_div hk).mpr hn
  cases i with
  | zero =>
    simp only [atoms,↓reduceIte,sub_zero,aim,clamp,Nat.sub_zero]
    rw [add_div] at h
    constructor
    · exact (le_min (by positivity : (0:ℝ) ≤ 1/k) (by norm_num : (0:ℝ) ≤ 1/2)).trans (le_max_right ..)
    exact max_le (by linarith only [h]) (min_le_left ..)
  | succ i =>
    unfold atoms
    rw [ite_eq_right (Nat.succ_ne_zero i), Nat.succ_sub_one]
    have e : ((n-i:ℕ):ℝ)/k = ((n-(i+1):ℕ):ℝ)/k + 1/k := by
      rw [←add_div,←Nat.cast_one (R := ℝ),←Nat.cast_add,
        show n-(i+1)+1 = n-i by omega]
    unfold aim clamp
    rw [e,Nat.cast_add (i+1) 1,Nat.cast_one,add_div]
    have hp : 0 ≤ 1/k := by positivity
    rw [sub_nonneg,sub_le_iff_le_add, ← max_add_add_left, ← min_add_add_left]
    constructor
    · exact max_le_max (by linarith only [hp]) (min_le_min (by linarith only [hp]) le_rfl)
    exact max_le_max (by linarith only [hp]) (min_le_min (by linarith only [hp]) (by linarith only [hp]))

theorem cdf_bounds (hw : cdf w n = 1) (hc : ∀ i ≤ n, w i ≤ 1/k) (hi : i < n) :
    1 - ((n-i:ℕ):ℝ)/k ≤ cdf w i ∧ cdf w i ≤ ((i+1:ℕ):ℝ)/k := by
  have hx : cdf w i ≤ ((i+1:ℕ):ℝ)/k := by
    apply le_trans (sum_le_card_nsmul _ _ (1/k) (fun x h => hc x (by
      have := mem_range.mp h;omega)))
    rw [card_range,nsmul_eq_mul,←mul_div_assoc,mul_one]
  have he : cdf w n = cdf w i + ∑ j ∈ range (n-i), w (i+1+j) := by
    unfold cdf
    conv_lhs => rw [show n+1=i+1+(n-i) by omega,sum_range_add]
  have hy : ∑ j ∈ range (n-i), w (i+1+j) ≤ ((n-i:ℕ):ℝ)/k := by
    apply le_trans (sum_le_card_nsmul _ _ (1/k) (fun j hj => hc _ (by
      have := mem_range.mp hj;omega)))
    rw [card_range,nsmul_eq_mul,←mul_div_assoc,mul_one]
  exact ⟨by linarith only [he,hy,hw],hx⟩

theorem linear_minimum (hw : cdf w n = 1) (hc : ∀ i ≤ n, w i ≤ 1/k)
    (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    quad n (atoms (aim n k)) (kernel (affine a b)) +
      2*b*(∑ i ∈ range n, (cdf w i - aim n k i)^2) ≤ quad n w (kernel (affine a b)) := by
  rw [linear_energy hw,linear_energy (aim_end n k)]
  have h : (∑ i ∈ range n, (cdf w i - aim n k i)^2) +
      (∑ i ∈ range n, bias (atoms (aim n k)) i ^ 2) ≤
        ∑ i ∈ range n, bias w i ^ 2 := by
    rw [←sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [bias,atom_cdf]
    obtain ⟨u,v⟩ := cdf_bounds hw hc (mem_range.mp hi)
    exact project (t := 1/2) u v
  linarith only [mul_le_mul_of_nonneg_left h hb]

end
end OptimalShift

#print axioms OptimalShift.project
#print axioms OptimalShift.atom_cdf
#print axioms OptimalShift.aim_end
#print axioms OptimalShift.aim_cap
#print axioms OptimalShift.cdf_bounds
#print axioms OptimalShift.linear_minimum
