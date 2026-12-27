import BWeighted

open Real
noncomputable section
namespace Bank

theorem rank_bound {l τ e : ℝ} {k : ℕ} {F : Series} (he : 0 < e) (hel : e ≤ l)
    (ht : 0 < τ) (hf : ∀ j, Profile τ (F j)) (hend : F (k+1) = 0)
    (hw : 0 < mass l k F) (hv : defect l k F ≤ e * mass l k F) :
    (Real.sqrt l - Real.sqrt e)^2 ≤ τ * (Real.log ((k:ℝ)+1)+1) := by
  have hl := he.trans_le hel
  let a := Real.sqrt l
  let b := Real.sqrt e
  have ha : 0 < a := Real.sqrt_pos.mpr hl
  have hb : 0 < b := Real.sqrt_pos.mpr he
  have hab : b ≤ a := Real.sqrt_le_sqrt hel
  have ha' : a^2 = l := Real.sq_sqrt hl.le
  have hb' : b^2 = e := Real.sq_sqrt he.le
  let r := (a-b)/a
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hab) ha.le
  have hr' : r < 1 := (div_lt_one ha).mpr (by linarith)
  have h := (weighted hl.le ht.le hf hend r hr'.le).trans
    (add_le_add (mul_le_mul_of_nonneg_left hv hr) le_rfl)
  have hs : l*r*(1-r) - r*e = (1-r)*(a-b)^2 := by
    rw [←ha',←hb']
    unfold r
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (mul_pos (sub_pos.mpr hr') hw)
  change (a-b)^2 * _ ≤ _
  have hh := congrArg (fun z => z * mass l k F) hs
  linarith only [h,hh]

theorem exponential {l τ e : ℝ} {k : ℕ} {F : Series} (he : 0 < e) (hel : e ≤ l)
    (ht : 0 < τ) (hf : ∀ j, Profile τ (F j)) (hend : F (k+1) = 0)
    (hw : 0 < mass l k F) (hv : defect l k F ≤ e * mass l k F) :
    Real.exp ((Real.sqrt l - Real.sqrt e)^2/τ - 1) ≤ k + 1 := by
  have h := rank_bound he hel ht hf hend hw hv
  rw [← Real.le_log_iff_exp_le (by positivity : (0:ℝ) < k + 1), sub_le_iff_le_add,
    div_le_iff₀ ht]
  linarith

end Bank
