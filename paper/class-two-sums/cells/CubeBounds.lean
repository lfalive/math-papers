import CubeSection

/-! Rigorous enclosures for strips and sections of the actual reciprocal
products, in terms of the endpoint expansion of the approximating polynomial. -/

noncomputable section
namespace OddCells
open MeasureTheory Set

def Rough (ks : List ℕ) : Prop := ∀ k ∈ ks, 2 ≤ k

def Regular (f : Kernel) : Prop :=
  ∀ k, 2 ≤ k → ContinuousOn (f k) (uIcc 0 1) ∧ ∀ x ∈ Icc 0 1, 0 ≤ f k x

def Dominated (f g : Kernel) : Prop :=
  ∀ k, 2 ≤ k → ∀ x ∈ Icc 0 1, f k x ≤ g k x

def rescale (f : Kernel) (d : ℕ → ℝ) : Kernel := fun k x => f k x / d k

def strip (f : Kernel) (ks : List ℕ) (a b : ℝ) : ℝ :=
  cumulative f ks b - cumulative f ks a

theorem fold_scale (p g : ℝ → ℝ) (d e : ℝ) (y : ℝ) :
    foldBin (fun x => p x/d) (fun z => g z/e) y =
      foldBin p g y / (d*e) := by
  simp only [foldBin,div_mul_div_comm,intervalIntegral.integral_div]

theorem cumulative_scale (f : Kernel) (d : ℕ → ℝ) (ks : List ℕ) (y : ℝ) :
    cumulative (rescale f d) ks y = cumulative f ks y / (ks.map d).prod := by
  induction ks generalizing y with
  | nil => simp [cumulative]
  | cons k ks ih =>
    rw [cumulative, funext ih, cumulative,List.map_cons,List.prod_cons]
    exact fold_scale _ _ _ _ _

theorem slice_scale (f : Kernel) (d : ℕ → ℝ) (ks : List ℕ) (y : ℝ) :
    slice (rescale f d) ks y = slice f ks y / (ks.map d).prod := by
  induction ks generalizing y with
  | nil => simp [slice]
  | cons k ks ih =>
    cases ks with
    | nil =>
      simp [slice,rescale]
      split <;> simp
    | cons l ls =>
      rw [slice, funext ih, slice,List.map_cons,List.prod_cons]
      exact fold_scale _ _ _ _ _

theorem strip_scale (f : Kernel) (d : ℕ → ℝ) (ks : List ℕ) (a b : ℝ) :
    strip (rescale f d) ks a b = strip f ks a b / (ks.map d).prod := by
  rw [strip,cumulative_scale,cumulative_scale,strip,sub_div]

theorem split_rough {k : ℕ} {ks : List ℕ} (h : Rough (k::ks)) :
    2 ≤ k ∧ Rough ks := ⟨h k (by simp),fun z hz => h z (by simp [hz])⟩

theorem decreasing_integrable (f : ℝ → ℝ) (hf : Monotone f) (y : ℝ)
    (p : ℝ → ℝ) (hp : ContinuousOn p (uIcc 0 1)) :
    IntervalIntegrable (fun x => p x * f (y-x)) volume 0 1 := by
  have hd : Antitone (fun x => f (y-x)) :=
    fun _ _ h => hf (sub_le_sub_left h y)
  exact hd.intervalIntegrable.continuousOn_mul hp

theorem cumulative_mono {f : Kernel} (hf : Regular f) {ks : List ℕ}
    (hr : Rough ks) : Monotone (cumulative f ks) := by
  induction ks with
  | nil => exact T_mono 0
  | cons k ks ih =>
    obtain ⟨hk,hks⟩ := split_rough hr
    have hm := ih hks
    obtain ⟨hc,hn⟩ := hf k hk
    intro a b hab
    simp only [cumulative,foldBin]
    exact intervalIntegral.integral_mono_on zero_le_one
      (decreasing_integrable _ hm _ _ hc) (decreasing_integrable _ hm _ _ hc)
      (fun x hx => mul_le_mul_of_nonneg_left (hm (sub_le_sub_right hab x)) (hn x hx))

theorem strip_nonneg {f : Kernel} (hf : Regular f) {ks : List ℕ}
    (hr : Rough ks) {a b : ℝ} (hab : a ≤ b) : 0 ≤ strip f ks a b :=
  sub_nonneg.mpr (cumulative_mono hf hr hab)

theorem strip_integrable {f : Kernel} (hf : Regular f) {k : ℕ} {ks : List ℕ}
    (hr : Rough (k::ks)) (a b : ℝ) :
    IntervalIntegrable (fun x => f k x * strip f ks (a-x) (b-x)) volume 0 1 := by
  obtain ⟨hk,hks⟩ := split_rough hr
  have hc := (hf k hk).1
  have hm := cumulative_mono hf hks
  simp only [strip,mul_sub]
  exact (decreasing_integrable _ hm _ _ hc).sub (decreasing_integrable _ hm _ _ hc)

theorem strip_step {f : Kernel} (hf : Regular f) {k : ℕ} {ks : List ℕ}
    (hr : Rough (k::ks)) (a b : ℝ) :
    strip f (k::ks) a b = ∫ x in (0:ℝ)..1, f k x * strip f ks (a-x) (b-x) := by
  obtain ⟨hk,hks⟩ := split_rough hr
  have hc := (hf k hk).1
  have hm := cumulative_mono hf hks
  simp only [strip,cumulative,foldBin,mul_sub]
  exact (intervalIntegral.integral_sub
    (decreasing_integrable _ hm b _ hc) (decreasing_integrable _ hm a _ hc)).symm

theorem compare_strips {f g : Kernel} (hf : Regular f) (hg : Regular g)
    (hfg : Dominated f g) {ks : List ℕ} (hr : Rough ks) {a b : ℝ} (hab : a ≤ b) :
    strip f ks a b ≤ strip g ks a b := by
  induction ks generalizing a b with
  | nil => simp [strip,cumulative]
  | cons k ks ih =>
    obtain ⟨hk,hks⟩ := split_rough hr
    rw [strip_step hf hr,strip_step hg hr]
    apply intervalIntegral.integral_mono_on zero_le_one
      (strip_integrable hf hr a b) (strip_integrable hg hr a b)
    intro x hx
    have h := sub_le_sub_right hab x
    exact mul_le_mul (hfg k hk x hx) (ih hks h)
      (strip_nonneg hf hks h) ((hg k hk).2 x hx)

theorem slice_nonneg {f : Kernel} (hf : Regular f) {ks : List ℕ}
    (hr : Rough ks) (y : ℝ) : 0 ≤ slice f ks y := by
  induction ks generalizing y with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨hk,hks⟩ := split_rough hr
    cases ks with
    | nil =>
      simp only [slice]
      split
      · next h => exact (hf k hk).2 y ⟨h.1.le,h.2⟩
      · exact le_rfl
    | cons l ls =>
      rw [slice,foldBin]
      exact intervalIntegral.integral_nonneg zero_le_one
        (fun x hx => mul_nonneg ((hf k hk).2 x hx) (ih hks _))

/-- A difference of increasing functions gives all needed one-dimensional
integrability statements, even for the initial discontinuous slice. -/
def Split (g : ℝ → ℝ) : Prop :=
  ∃ u v : ℝ → ℝ, Monotone u ∧ Monotone v ∧ g = fun x => u x - v x

theorem folded_mono {p u : ℝ → ℝ} (hc : ContinuousOn p (uIcc 0 1))
    (hp : ∀ x ∈ Icc 0 1, 0 ≤ p x) (hm : Monotone u) :
    Monotone (foldBin p u) := by
  intro a b hab
  exact intervalIntegral.integral_mono_on zero_le_one
    (decreasing_integrable _ hm _ _ hc) (decreasing_integrable _ hm _ _ hc)
    (fun x hx => mul_le_mul_of_nonneg_left (hm (sub_le_sub_right hab x)) (hp x hx))

theorem folded_split {p u : ℝ → ℝ} (hc : ContinuousOn p (uIcc 0 1))
    (hp : ∀ x ∈ Icc 0 1, 0 ≤ p x) (hm : Split u) :
    Split (foldBin p u) := by
  obtain ⟨g,h,hg,hh,rfl⟩ := hm
  refine ⟨foldBin p g,foldBin p h,folded_mono hc hp hg,folded_mono hc hp hh,?_⟩
  ext y
  simp only [foldBin,mul_sub]
  exact intervalIntegral.integral_sub (decreasing_integrable _ hg _ _ hc)
    (decreasing_integrable _ hh _ _ hc)

theorem split_integrable {p u : ℝ → ℝ} (hc : ContinuousOn p (uIcc 0 1))
    (hm : Split u) (y : ℝ) :
    IntervalIntegrable (fun x => p x * u (y-x)) volume 0 1 := by
  obtain ⟨g,h,hg,hh,rfl⟩ := hm
  simp only [mul_sub]
  exact (decreasing_integrable _ hg _ _ hc).sub (decreasing_integrable _ hh _ _ hc)

theorem split_one {f : Kernel} (hf : Regular f)
    (hd : ∀ k, 2 ≤ k → AntitoneOn (f k) (Icc 0 1)) {k : ℕ} (hk : 2 ≤ k) :
    Split (slice f [k]) := by
  let A : ℝ → ℝ := fun t => if 0 < t then f k 0 else 0
  have hn := (hf k hk).2
  have h0 : 0 ≤ f k 0 := hn _ ⟨le_rfl,zero_le_one⟩
  have ha : Monotone A := by
    intro x y h
    unfold A
    split_ifs <;> linarith
  have hh (x : ℝ) : 0 ≤ A x - slice f [k] x := by
    simp only [A,slice]
    by_cases h : 0 < x ∧ x ≤ 1
    · rw [ite_eq_left h,ite_eq_left h.1]
      exact sub_nonneg.mpr (hd k hk ⟨le_rfl,zero_le_one⟩ ⟨h.1.le,h.2⟩ h.1.le)
    · simp only [ite_eq_right h,sub_zero]
      split <;> first | assumption | exact le_rfl
  refine ⟨A, (fun t => A t - slice f [k] t),ha,?_,?_⟩
  · intro x y h
    change A x - slice f [k] x ≤ A y - slice f [k] y
    by_cases hx : 0 < x
    · have hy := lt_of_lt_of_le hx h
      by_cases hu : y ≤ 1
      · simp only [A,slice,ite_eq_left hx,ite_eq_left hy,ite_eq_left (And.intro hx (h.trans hu)),
          ite_eq_left (And.intro hy hu)]
        exact sub_le_sub_left (hd k hk ⟨hx.le,h.trans hu⟩ ⟨hy.le,hu⟩ h) _
      · have hs : slice f [k] y = 0 := by simp [slice,hu]
        rw [hs,sub_zero]
        exact le_trans (sub_le_self _ (slice_nonneg hf (ks := [k]) (by simpa [Rough] using hk) x)) (ha h)
    · have hs : A x - slice f [k] x = 0 := by simp [A,slice,hx]
      rw [hs]
      exact hh _
  · ext x
    simp

theorem split_slices {f : Kernel} (hf : Regular f)
    (hd : ∀ k, 2 ≤ k → AntitoneOn (f k) (Icc 0 1))
    {ks : List ℕ} (hr : Rough ks) : Split (slice f ks) := by
  induction ks with
  | nil =>
    exact ⟨fun _ => 0,fun _ => 0,monotone_const,monotone_const,by simp [slice]⟩
  | cons k ks ih =>
    obtain ⟨hk,hks⟩ := split_rough hr
    cases ks with
    | nil => exact split_one hf hd hk
    | cons l ls =>
      rw [slice]
      exact folded_split (hf k hk).1 (hf k hk).2 (ih hks)

theorem slices_integrable (k : ℕ) {ks : List ℕ} (hn : ks ≠ [])
    (d : ℕ → ℝ) (y : ℝ) :
    IntervalIntegrable (fun x => rescale approx d k x *
      slice (rescale approx d) ks (y-x)) volume 0 1 := by
  simp only [slice_scale,slice_eq ks hn,rescale,div_mul_div_comm]
  exact (sum_integrable (terms ks) k 1 y).div_const _

theorem compare_slices {f : Kernel} {d : ℕ → ℝ}
    (hf : Regular f) (hd : ∀ k, 2 ≤ k → AntitoneOn (f k) (Icc 0 1))
    (hg : Regular (rescale approx d))
    (hfg : Dominated f (rescale approx d))
    {ks : List ℕ} (hr : Rough ks) (y : ℝ) :
    slice f ks y ≤ slice (rescale approx d) ks y := by
  induction ks generalizing y with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨hk,hks⟩ := split_rough hr
    cases ks with
    | nil =>
      simp only [slice]
      split
      · next h => exact hfg k hk y ⟨h.1.le,h.2⟩
      · exact le_rfl
    | cons l ls =>
      have hi := split_integrable (hf k hk).1 (split_slices hf hd hks) y
      rw [slice,slice,foldBin,foldBin]
      apply intervalIntegral.integral_mono_on zero_le_one hi
        (slices_integrable k (List.cons_ne_nil _ _) d y)
      intro x hx
      exact mul_le_mul (hfg k hk x hx) (ih hks _)
        (slice_nonneg hf hks _) ((hg k hk).2 x hx)


def recip (k : ℕ) (x : ℝ) : ℝ := 1/((k:ℝ)+x)

def lowerDen (k : ℕ) : ℝ := (2*(k:ℝ)+1)^8

def upperDen (k : ℕ) : ℝ := lowerDen k - 1

theorem lowerDen_pos (k : ℕ) : 0 < lowerDen k := by unfold lowerDen; positivity

theorem upperDen_pos (k : ℕ) (hk : 2 ≤ k) : 0 < upperDen k := by
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  exact sub_pos.mpr (one_lt_pow₀ (by linarith) (by decide))

theorem recip_regular : Regular recip := by
  intro k hk
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  constructor
  · rw [uIcc_of_le zero_le_one]
    apply ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
    intro x hx
    change (k:ℝ)+x ≠ 0
    linarith [hx.1]
  · intro x hx
    exact div_nonneg zero_le_one (by linarith [hx.1])

theorem recip_decreasing (k : ℕ) (hk : 2 ≤ k) : AntitoneOn (recip k) (Icc 0 1) := by
  intro x hx y _ hxy
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  exact one_div_le_one_div_of_le (by linarith [hx.1]) (add_le_add_right hxy _)

theorem upper_regular : Regular (rescale approx upperDen) := by
  intro k hk
  constructor
  · exact ((jet_cont k 0).div_const _).continuousOn
  · intro x hx
    exact le_trans ((recip_regular k hk).2 x hx) (jet_encloses hk hx.1 hx.2).2

theorem lower_regular : Regular (rescale approx lowerDen) := by
  intro k hk
  constructor
  · exact ((jet_cont k 0).div_const _).continuousOn
  · intro x hx
    have hu := (upper_regular k hk).2 x hx
    have hp := upperDen_pos k hk
    have hn : 0 ≤ approx k x := by
      simpa using (le_div_iff₀ hp).mp hu
    exact div_nonneg hn (lowerDen_pos k).le

theorem strip_bounds {ks : List ℕ} (hr : Rough ks) {a b : ℝ} (hab : a ≤ b) :
    let value := evaluate (terms ks) 0 b - evaluate (terms ks) 0 a
    value / (ks.map lowerDen).prod ≤ strip recip ks a b ∧
    strip recip ks a b ≤ value / (ks.map upperDen).prod := by
  have hl : Dominated (rescale approx lowerDen) recip :=
    fun _ hk _ hx => (jet_encloses hk hx.1 hx.2).1
  have hu : Dominated recip (rescale approx upperDen) :=
    fun _ hk _ hx => (jet_encloses hk hx.1 hx.2).2
  have hlo := compare_strips lower_regular recip_regular hl hr hab
  have hhi := compare_strips recip_regular upper_regular hu hr hab
  rw [strip_scale] at hlo hhi
  simpa only [strip,cumulative_eq] using And.intro hlo hhi

theorem slice_upper {ks : List ℕ} (hr : Rough ks) (hn : ks ≠ []) (r : ℝ) :
    slice recip ks r ≤ evaluate (terms ks) 1 r / (ks.map upperDen).prod := by
  have hu : Dominated recip (rescale approx upperDen) :=
    fun _ hk _ hx => (jet_encloses hk hx.1 hx.2).2
  have hh := compare_slices recip_regular recip_decreasing upper_regular hu hr r
  rw [slice_scale,slice_eq ks hn] at hh
  exact hh

end OddCells
