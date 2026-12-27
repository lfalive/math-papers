import BDensity

open MeasureTheory Real Set
noncomputable section
namespace Bank

/-- A continuous cutoff, exactly one away from the two short end intervals. -/
def cap (z u t : ℝ) := max 0 (min 1 (min ((t-z)/z) ((u-t)/(u/2))))

def base (z u t : ℝ) := cap z u t / max z t
def area (z u : ℝ) := ∫ t, base z u t
def density (z u t : ℝ) := base z u t / area z u

variable {z u t : ℝ}

lemma base_cont (hz : 0 < z) (u : ℝ) : Continuous (base z u) := by
  have ha : Continuous (cap z u) := by
    unfold cap
    exact continuous_const.max (continuous_const.min
      (((continuous_id.sub continuous_const).div_const z).min
      ((continuous_const.sub continuous_id).div_const (u/2))))
  exact ha.div (continuous_const.max continuous_id)
    (fun _ => (hz.trans_le (le_max_left _ _)).ne')

lemma base_nn (hz : 0 < z) (u t : ℝ) : 0 ≤ base z u t :=
  div_nonneg (le_max_left _ _) (hz.le.trans (le_max_left _ _))

lemma base_supp (hz : 0 < z) (hu : 0 < u) (h : base z u t ≠ 0) : z < t ∧ t < u := by
  have hn : cap z u t ≠ 0 := fun he => h (by simp [base,he])
  unfold cap at hn
  constructor
  · by_contra! ht
    exact hn (max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hz.le))))
  · by_contra! ht
    exact hn (max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by positivity)))))

lemma base_compact (hz : 0 < z) (hu : 0 < u) : HasCompactSupport (base z u) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=z) (b:=u))
  intro t ht
  have hs := base_supp hz hu ht
  exact ⟨hs.1.le,hs.2.le⟩

lemma core (hz : 0 < z) (hu : 0 < u) (ht : t ∈ Icc (2*z) (u/2)) :
    base z u t = t⁻¹ := by
  have ha : 1 ≤ (t-z)/z := (le_div_iff₀ hz).mpr (by linarith [ht.1])
  have hb : 1 ≤ (u-t)/(u/2) := (le_div_iff₀ (by positivity : 0 < u/2)).mpr (by linarith [ht.2])
  rw [base,cap,min_eq_left (le_min ha hb),max_eq_right zero_le_one,
    max_eq_right (show z ≤ t by linarith [ht.1]),one_div]

lemma normalizer (hz : 0 < z) (hu : 0 < u) (hw : 4*z ≤ u) :
    Real.log ((u/2)/(2*z)) ≤ area z u := by
  have ha : 2*z ≤ u/2 := by linarith
  unfold area
  rw [← integral_inv_of_pos (by positivity : 0 < 2*z) (by positivity : 0 < u/2),
    intervalIntegral.integral_of_le ha]
  apply le_trans _ (setIntegral_le_integral
    ((base_cont hz u).integrable_of_hasCompactSupport (base_compact hz hu))
    (Filter.Eventually.of_forall (base_nn hz u)) (s:=Ioc (2*z) (u/2)))
  exact le_of_eq (setIntegral_congr_fun measurableSet_Ioc (fun t ht =>
    (core hz hu ⟨ht.1.le,ht.2⟩).symm))

lemma mark_density (hz : 0 < z) (hu : 0 < u) (ha : 0 < area z u) :
    Mark (density z u) := by
  refine ⟨(base_cont hz u).div_const _,fun t => div_nonneg (base_nn hz _ _) ha.le,
    ⟨z,u,hz,?_⟩,?_⟩
  · intro t ht
    have he := base_supp hz hu (t:=t) (by intro h; exact ht (by simp [density,h]))
    exact ⟨he.1.le,he.2.le⟩
  · unfold density
    rw [integral_div]
    exact div_self ha.ne'

lemma cap_bound (z u t : ℝ) : cap z u t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma density_bound (hz : 0 < z) (ha : 0 < area z u) (ht : z ≤ t) :
    t*density z u t ≤ 1 / area z u := by
  rw [density,base,max_eq_right ht,← mul_div_assoc,mul_div_cancel₀ _ (hz.trans_le ht).ne']
  exact div_le_div_of_nonneg_right (cap_bound _ _ _) ha.le

end Bank
