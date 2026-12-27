import KStrong
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

namespace Kimberling
open Filter Topology

private theorem weighted_abs {u v w a b L d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : a+b = 1) (hd : 0 < d)
    (hu : L-d ≤ |u|) (hv : |v| ≤ L+d) (hw : |w| ≤ L+d)
    (he : |u+a*v+b*w| ≤ d) : a * |u+v| ≤ 3*d := by
  obtain ⟨v1,v2⟩ := abs_le.mp hv
  obtain ⟨w1,w2⟩ := abs_le.mp hw
  obtain ⟨e1,e2⟩ := abs_le.mp he
  have ea : a*d ≤ d := by nlinarith
  have eb : b*d ≤ d := by nlinarith
  have ex : a*u+b*u = u := by linear_combination u * hs
  rw [← abs_of_pos ha,← abs_mul,abs_le]
  rcases le_abs.mp hu with h|h
  · have hl := mul_le_mul_of_nonneg_left (show -(2*d) ≤ u+v by linarith) ha.le
    have hr := mul_le_mul_of_nonneg_left (show -(2*d) ≤ u+w by linarith) hb.le
    constructor <;> linarith
  · have hl := mul_le_mul_of_nonneg_left (show u+v ≤ 2*d by linarith) ha.le
    have hr := mul_le_mul_of_nonneg_left (show u+w ≤ 2*d by linarith) hb.le
    constructor <;> linarith

theorem tendsto_sub_fixed {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) (a : ℝ) :
    Tendsto (fun i => x i - a) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [hx.eventually (eventually_ge_atTop (b+a))] with i hi
  linarith

def Ceiling (g : ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ᶠ t in atTop, |g t| < L + e

def Peak (g : ℝ → ℝ) (L : ℝ) (x : ℕ → ℝ) : Prop :=
  Tendsto x atTop atTop ∧ Tendsto (fun i => |g (x i)|) atTop (𝓝 L)

def Blend (g : ℝ → ℝ) (p q a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ a+b=1 ∧
    Tendsto (fun t => g t + a * g (t-p) + b * g (t-q)) atTop (𝓝 0)

variable {g : ℝ → ℝ} {L p q a b : ℝ} {x : ℕ → ℝ}

theorem Blend.swap (h : Blend g p q a b) : Blend g q p b a := by
  refine ⟨h.2.1,h.1,(add_comm _ _).trans h.2.2.1,h.2.2.2.congr' ?_⟩
  exact Eventually.of_forall fun _ => by ring

theorem anti (hc : Ceiling g L) (h : Blend g p q a b) (hx : Peak g L x) :
    Tendsto (fun i => g (x i - p) + g (x i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  let d := a * e / 4
  have ha := h.1
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [hx.2.eventually (lt_mem_nhds (show L-d < L by linarith)),
    (tendsto_sub_fixed hx.1 p).eventually (hc d hd),
    (tendsto_sub_fixed hx.1 q).eventually (hc d hd),
    (h.2.2.2.comp hx.1).eventually (Metric.ball_mem_nhds (0 : ℝ) hd)] with i hu hv hw hf
  rw [Function.comp_apply,Real.dist_eq,sub_zero] at hf
  have ht := weighted_abs ha h.2.1 h.2.2.1 hd hu.le hv.le hw.le hf.le
  rw [Real.dist_eq,sub_zero,add_comm]
  apply lt_of_mul_lt_mul_left _ ha.le
  dsimp [d] at ht
  nlinarith

theorem peak_shift (hc : Ceiling g L) (h : Blend g p q a b) (hx : Peak g L x) :
    Peak g L (fun i => x i - p) := by
  refine ⟨tendsto_sub_fixed hx.1 p,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro e he
  have hp : 0 < e/2 := by positivity
  filter_upwards [(Metric.tendsto_nhds.mp (anti hc h hx) _ hp),
    (Metric.tendsto_nhds.mp hx.2 _ hp)] with i hi hj
  rw [Real.dist_eq,sub_zero] at hi
  rw [Real.dist_eq] at hj ⊢
  have h1 := abs_abs_sub_abs_le_abs_sub (g (x i-p)) (-g (x i))
  rw [abs_neg,sub_neg_eq_add] at h1
  rw [abs_lt] at hj ⊢
  rw [abs_le] at h1
  constructor <;> linarith

#print axioms Kimberling.anti
#print axioms Kimberling.peak_shift

end Kimberling
