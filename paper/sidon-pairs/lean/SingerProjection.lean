import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp

/-! Pairwise independence of the tests in a fixed row. The centre and
the discrete decoding may be fixed arbitrarily before drawing the two
Haar coordinates (slope and continuous displacement). -/

noncomputable section
namespace SingerProjection
open MeasureTheory ProbabilityTheory
abbrev T := UnitAddCircle
abbrev plane := T × T
abbrev mu : Measure T := AddCircle.haarAddCircle
abbrev law := mu.prod mu

def pair (a b : ℤ) : plane →+ plane where
  toFun z := (a • z.1 - z.2, b • z.1 - z.2)
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk]
    congr 1 <;> abel

theorem onto (a b : ℤ) (hne : a ≠ b) : Function.Surjective (pair a b) := by
  rintro ⟨u,v⟩
  obtain ⟨s,hs⟩ := DivisibleBy.surjective_smul T ℤ (sub_ne_zero.mpr hne) (u-v)
  change (a-b) • s = u-v at hs
  rw [sub_smul] at hs
  refine ⟨(s,b • s - v), ?_⟩
  change (a • s - (b • s - v), b • s - (b • s - v)) = (u,v)
  rw [← sub_add, hs, sub_add_cancel, sub_sub_cancel]

theorem uniform {a b : ℤ} (hne : a ≠ b) :
    MeasurePreserving (pair a b) law law := by
  refine AddMonoidHom.measurePreserving ?_ (onto _ _ hne) rfl
  change Continuous (fun z : plane => (a • z.1 - z.2, b • z.1 - z.2))
  fun_prop

def error (a : ℤ) (z : plane) := a • z.1 - z.2

theorem marginal (a : ℤ) : MeasurePreserving (error a) law mu :=
  measurePreserving_fst.comp (uniform (show a ≠ a + 1 by omega))

theorem pairwise_independent {a b : ℤ} (h : a ≠ b) :
    IndepFun (error a) (error b) law := by
  rw [indepFun_iff_map_prod_eq_prod_map_map
    (marginal a).measurable.aemeasurable (marginal b).measurable.aemeasurable,
    (marginal a).map_eq, (marginal b).map_eq]
  exact (uniform h).map_eq

theorem arc (x : T) {p : ℝ} (hp : p ≤ 1) :
    mu (Metric.ball x (p/2)) = ENNReal.ofReal p := by
  have h : (volume : Measure T) = mu := by
    simp [AddCircle.volume_eq_smul_haarAddCircle, mu]
  rw [← h, ← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall,
    mul_div_cancel₀ p (by norm_num : (2 : ℝ) ≠ 0), min_eq_right hp]

def event (t : ℤ) (c : T) (p : ℝ) (x : ℤ) : Set plane :=
  error (2*x-t) ⁻¹' Metric.ball c (p/2)

def hit (t : ℤ) (c : T) (p : ℝ) (x : ℤ) : plane → ℝ :=
  (event t c p x).indicator 1

variable (t : ℤ) (c : T) (p : ℝ)

lemma event_meas (x : ℤ) : MeasurableSet (event t c p x) :=
  (marginal _).measurable measurableSet_ball

lemma lp (x : ℤ) : MemLp (hit t c p x) 2 law :=
  MemLp.indicator (event_meas t c p x).nullMeasurableSet (memLp_const (1 : ℝ))

lemma hit_integral (hp : 0 < p) (h1 : p ≤ 1) (x : ℤ) :
    (∫ z, hit t c p x z ∂law) = p := by
  unfold hit
  rw [integral_indicator_one (event_meas _ _ _ _), Measure.real, event,
    (marginal _).measure_preimage measurableSet_ball.nullMeasurableSet,
    arc c h1, ENNReal.toReal_ofReal hp.le]

lemma hit_indep {x y : ℤ} (h : x ≠ y) :
    IndepFun (hit t c p x) (hit t c p y) law := by
  let g : T → ℝ := (Metric.ball c (p/2)).indicator 1
  have hg : Measurable g := measurable_const.indicator measurableSet_ball
  have he (a : ℤ) : hit t c p a = g ∘ error (2*a-t) := by
    ext z
    simp [hit, g, event, Set.indicator, Function.comp]
  rw [he x, he y]
  exact (pairwise_independent (show 2*x-t ≠ 2*y-t by omega)).comp hg hg

def count (s : Finset ℤ) : plane → ℝ := ∑ x ∈ s, hit t c p x

theorem count_variance (hp : 0 < p) (h1 : p ≤ 1) (s : Finset ℤ) :
    variance (count t c p s) law ≤ s.card * p := by
  unfold count
  rw [IndepFun.variance_sum (fun x _ => lp t c p x)
    (fun _ _ _ _ h => hit_indep t c p h)]
  have hb (x : ℤ) : variance (hit t c p x) law ≤ p := by
    have hsq : (hit t c p x)^2 = hit t c p x := by
      ext z
      simp [hit, Set.indicator]
    refine (variance_le_expectation_sq (lp t c p x).aestronglyMeasurable).trans ?_
    rw [hsq, hit_integral t c p hp h1]
  simpa using (Finset.sum_le_sum (s := s) (fun x _ => hb x))

theorem half_tail (hp : 0 < p) (h1 : p ≤ 1) {s : Finset ℤ} (hs : s.Nonempty) :
    law {z | count t c p s z < s.card * p / 2} ≤ ENNReal.ofReal (4 / (s.card * p)) := by
  have hm : 0 < (s.card : ℝ) * p := mul_pos
    (Nat.cast_pos.mpr (Finset.card_pos.mpr hs)) hp
  have h2 : MemLp (count t c p s) 2 law :=
    memLp_finsetSum' s (fun x _ => lp t c p x)
  have hev : (∫ z, count t c p s z ∂law) = s.card * p := by
    unfold count
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun x _ => (lp t c p x).integrable (by norm_num))]
    simp [hit_integral t c p hp h1]
  have h := meas_ge_le_variance_div_sq h2 (half_pos hm)
  rw [hev] at h
  apply le_trans _ (h.trans (ENNReal.ofReal_le_ofReal ?_))
  · apply measure_mono
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz ⊢
    exact le_trans (by linarith only [hz] :
      ↑s.card * p / 2 ≤ -(count t c p s z - ↑s.card * p)) (neg_le_abs _)
  · apply le_trans (div_le_div_of_nonneg_right (count_variance t c p hp h1 s)
      (sq_nonneg _))
    apply le_of_eq
    field_simp
    norm_num

#print axioms uniform
#print axioms hit_indep
#print axioms count_variance
#print axioms half_tail
end SingerProjection
