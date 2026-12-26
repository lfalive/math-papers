import Slice389

/-! Add a centre to the exceptional row. Neither the exceptional score nor
its product with the other tests is assumed to be increasing. -/
open Finset
namespace WoW389.Grid
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def resample (v : V) (t : ℕ) (f : World V → ℝ) (x : World V) : ℝ :=
  (∑ c : Tag, ind (c.val < t) * f (Function.update x v c))/700

theorem resample_integral (v : V) (t : ℕ) (f g : World V → ℝ)
    (h : ∀ x c, g (Function.update x v c) = g x) :
    avg (fun x => resample v t f x * g x) =
      avg (fun x => ind ((x v).val < t) * f x * g x) := by
  let F : World V × Tag → ℝ := fun z => ind ((z.1 v).val < t) * f z.1 * g z.1
  have eq := Equiv.sum_comp (switchAt v) F
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  simp only [F,switchAt,Equiv.coe_fn_mk,Function.update_self,h] at eq
  change (∑ x : World V, ∑ c : Tag,
    ind (c.val < t) * f (Function.update x v c) * g x) =
    ∑ x : World V, ∑ _ : Tag, ind ((x v).val < t) * f x * g x at eq
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at eq
  unfold avg
  apply congrArg (fun a : ℝ => a / (Fintype.card (World V) : ℝ))
  have he : ∀ x, resample v t f x * g x =
      (∑ c : Tag, ind (c.val < t) * f (Function.update x v c) * g x)/700 := by
    intro x
    rw [← sum_mul, resample,div_mul_eq_mul_div]
  simp_rw [he,div_eq_mul_inv]
  rw [← sum_mul,eq,Nat.cast_ofNat]
  ring

theorem resample_avg (v : V) (t : ℕ) (f : World V → ℝ) :
    avg (resample v t f) = avg (fun x => ind ((x v).val < t) * f x) := by
  simpa only [mul_one] using resample_integral v t f (fun _ => 1) (fun _ _ => rfl)

theorem resample_upper (v : V) {t : ℕ} (ht : t ≤ 700) {f : World V → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hm : Monotone f) :
    avg (resample v t f) ≤ rate t * avg f := by
  let I : World V → ℝ := fun x => ind (t ≤ (x v).val)
  have hi : Monotone I := fun _ _ h => ind_le (fun z => z.trans (h v))
  have h1 := assoc_avg (f := I) (fun _ => ind_nn _) hf hi hm
  have h2 : avg I = 1-rate t := by
    simpa only [mul_one,avg_const] using avg_above v t ht (fun _ => 1) (fun _ _ => rfl)
  have h3 : ∀ x, I x * f x = f x - ind ((x v).val < t) * f x := by
    intro x
    by_cases h : (x v).val < t
    · simp [I,h,not_le.mpr h]
    · simp [I,h,le_of_not_gt h]
  simp_rw [h3] at h1
  rw [h2,avg_sub] at h1
  rw [resample_avg]
  linarith only [h1]

def award (p t : ℕ) (A : Finset V) (v : V) (w : ℝ) (x : World V) :=
  if (x v).val < t then passed t A x + w * blank p A x else 1

theorem award_lower (p t : ℕ) (hp : 0 < p) (ht : p < 700) (hpt : p ≤ t) (hu : t ≤ 700)
    (A : Finset V) (hne : 0 < A.card) {v : V} (hv : v ∉ A)
    {f : World V → ℝ} (hf : ∀ x, 0 ≤ f x) (hm : Monotone f)
    {w b : ℝ} (hw : b ≤ w) (hb : b*(1-rate p ^ A.card) ≤ 1-ltTwo t A.card)
    (hc : b * rate p ^ A.card ≤ ltTwo t A.card) :
    (1-rate t * ltTwo t A.card + rate t * b * rate p ^ A.card) * avg f ≤
      avg (fun x => f x * award p t A v w x) := by
  have hnn : ∀ x, 0 ≤ resample v t f x := fun _ =>
    div_nonneg (sum_nonneg fun _ _ => mul_nonneg (ind_nn _) (hf _)) (by norm_num)
  have hm' : Monotone (resample v t f) := by
    intro x y h
    refine div_le_div_of_nonneg_right (sum_le_sum fun c _ => ?_) (by norm_num)
    refine mul_le_mul_of_nonneg_left (hm ?_) (ind_nn _)
    intro i
    by_cases e : i = v
    · subst i; simp
    · rw [Function.update_of_ne e,Function.update_of_ne e]
      exact h i
  let Z := fun x : World V => passed t A x + w * blank p A x
  have h1 := augmented p t hp ht hpt hu A hne hnn hm' hw hb
  have h2 := resample_integral v t f Z (fun _ _ => by simp only [Z,passed,blank,hits_skip hv])
  have h3 := resample_upper v hu hf hm
  have h4 : ∀ x, f x * award p t A v w x =
      f x - ind ((x v).val < t) * f x + ind ((x v).val < t) * f x * Z x := by
    intro x
    by_cases hh : (x v).val < t <;> simp [award,Z,hh]
  simp_rw [h4]
  rw [avg_add,avg_sub,← resample_avg,← h2]
  have h5 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hc)
  unfold Z
  linarith only [h1,h5]

theorem blank_cap (p t : ℕ) (hpt : p ≤ t) (hu : t ≤ 700) (l : ℕ) {b : ℝ} (hb : b ≤ 1) :
    b * rate p ^ l ≤ ltTwo t l := by
  have hp : rate p ≤ rate t := by unfold rate; gcongr
  have h : 0 ≤ 1-rate t := sub_nonneg.mpr (rate_mem hu).2
  have h' := (rate_mem hu).1
  have hz := (rate_mem (hpt.trans hu)).1
  refine (mul_le_of_le_one_left (pow_nonneg hz _) hb).trans ?_
  exact (pow_le_pow_left₀ hz hp _).trans (le_add_of_nonneg_right (by positivity))

#print axioms award_lower
end
end WoW389.Grid
