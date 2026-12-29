import Mathlib

namespace GoldbachTransfer
open Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Unnormalised Fourier coefficients, using the positive character. -/
def raw (f : G → ℝ) (χ : AddChar G ℂ) : ℂ := ∑ x,(f x:ℂ)*χ x

def corr (f : G → ℝ) (a : G) : ℝ := ∑ x,f x*f (x+a)

lemma autocorr (f : G → ℝ) (χ : AddChar G ℂ) :
    raw (corr f) χ = ((‖raw f χ‖^2:ℝ):ℂ) := by
  rw [Complex.sq_norm,← Complex.mul_conj]
  unfold raw
  simp only [corr,Complex.ofReal_sum,Complex.ofReal_mul,map_sum,map_mul,Complex.conj_ofReal,
    sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x _
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ ?_
  intro a
  change (f x:ℂ)*f (x+a)*χ a = (f (x+a):ℂ)*χ (x+a)*((f x:ℂ)*conj (χ x))
  rw [← AddChar.map_neg_eq_conj]
  have he : χ (-x) * χ (x+a)=χ a := by rw [←AddChar.map_add_eq_mul,neg_add_cancel_left]
  linear_combination -(f x:ℂ)*f (x+a)*he

lemma parseval (f : G → ℝ) :
    (∑ χ,‖raw f χ‖^2) = Fintype.card G * ∑ x,(f x)^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [←autocorr]
  unfold raw
  rw [sum_comm]
  simp_rw [←mul_sum,AddChar.sum_apply_eq_ite]
  rw [sum_eq_single (0:G)]
  · simp only [corr,add_zero,↓reduceIte,Complex.ofReal_sum,Complex.ofReal_mul,
      Complex.ofReal_natCast,Complex.ofReal_pow]
    simp_rw [sq]
    ring
  · intro a _ ha
    simp [ha]
  simp

def corners (f : G → ℝ) (x a b : G) : ℝ :=
  f x*f (x+a)*(f (x+b)*f (x+b+a))

def plane (f : G → ℝ) (a b : G) : ℝ := ∑ x,corners f x a b

/-- The eighth power of the unnormalised U³ norm in its sum of squares form. -/
def cube (f : G → ℝ) : ℝ := ∑ a,∑ b,plane f a b ^ 2

lemma expand_corr (f : G → ℝ) (a : G) : (corr f a)^2 = ∑ b,plane f a b := by
  simp only [corr,sq,sum_mul,mul_sum,plane]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun b x => corners f x a b)]
  refine sum_congr rfl ?_
  intro x _
  symm
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => mul_comm _ _)

theorem fourth (f : G → ℝ) :
    (∑ χ,‖raw f χ‖^4) = Fintype.card G * ∑ a,∑ b,plane f a b := by
  have he : ∀ χ, ‖raw f χ‖^4 = ‖raw (corr f) χ‖^2 := by
    intro χ
    rw [autocorr,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    ring
  simp_rw [he,parseval,expand_corr]

def fiber (f g : G → ℝ) (t x : G) := f x * g (t-x)

lemma plane_sum (f g : G → ℝ) (a b : G) :
    (∑ t,plane (fiber f g t) a b) = plane f a b * plane g (-a) (-b) := by
  unfold plane
  rw [sum_comm,sum_mul]
  refine sum_congr rfl ?_
  intro x _
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ ?_
  intro t
  simp only [Equiv.subRight_apply,corners,fiber,sub_add_eq_sub_sub]
  simp only [sub_eq_add_neg]
  ring

theorem fiber_identity (f g : G → ℝ) :
    (∑ t,∑ χ, ‖raw (fiber f g t) χ‖^4) =
    Fintype.card G * ∑ a,∑ b,plane f a b * plane g (-a) (-b) := by
  simp_rw [fourth]
  rw [←mul_sum,sum_comm]
  apply congrArg
  refine sum_congr rfl ?_
  intro a _
  rw [sum_comm]
  simp_rw [plane_sum]

theorem fiber_fourth (f g : G → ℝ) :
    (∑ t,∑ χ, ‖raw (fiber f g t) χ‖^4)^2 ≤
      (Fintype.card G:ℝ)^2 * (cube f * cube g) := by
  rw [fiber_identity,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h := sum_mul_sq_le_sq_mul_sq (univ:Finset (G × G))
    (fun u => plane f u.1 u.2) (fun u => plane g (-u.1) (-u.2))
  simp only [Fintype.sum_prod_type] at h
  have hn : ∀ h : G → ℝ,(∑ x,h (-x)) = ∑ x,h x :=
    fun _ => Fintype.sum_equiv (Equiv.neg G) _ _ (fun _ => rfl)
  have hg : (∑ a,∑ b,plane g (-a) (-b) ^ 2) = cube g := by
    rw [hn (fun a => ∑ b,plane g a (-b) ^ 2)]
    exact sum_congr rfl fun a _ => hn (fun b => plane g a b ^ 2)
  rw [hg] at h
  exact h


lemma sq_pair (x y : ℝ) : (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x-y)]

lemma fourth_pair (u v : ℂ) : ‖u+v‖^4 ≤ 8*(‖u‖^4+‖v‖^4) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 4
  have h' := pow_le_pow_left₀ (sq_nonneg _) (sq_pair ‖u‖ ‖v‖) 2
  nlinarith only [h,h',sq_pair (‖u‖^2) (‖v‖^2)]

def error (f g : G → ℝ) (t x : G) := fiber f f t x - fiber g g t x

lemma error_split (f g : G → ℝ) (t : G) (χ : AddChar G ℂ) :
    raw (error f g t) χ = raw (fiber (f-g) f t) χ + raw (fiber g (f-g) t) χ := by
  unfold raw
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x _
  simp only [error,fiber,Pi.sub_apply,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

theorem outliers (f g : G → ℝ) (s : Finset G) (δ : ℝ) (hδ : 0 ≤ δ)
    (hs : ∀ t ∈ s,∃ χ : AddChar G ℂ,δ ≤ ‖raw (error f g t) χ‖) :
    ((s.card:ℝ)*δ^4)^2 ≤
      128*(Fintype.card G:ℝ)^2*cube (f-g)*(cube f + cube g) := by
  have hm : (s.card:ℝ)*δ^4 ≤ ∑ t,∑ χ, ‖raw (error f g t) χ‖^4 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ s) (by intros; positivity))
    refine sum_le_sum fun t ht => ?_
    obtain ⟨χ,hχ⟩ := hs t ht
    exact (pow_le_pow_left₀ hδ hχ 4).trans
      (single_le_sum (f:=fun ξ => ‖raw (error f g t) ξ‖^4) (by intros; positivity) (mem_univ χ))
  let A := ∑ t,∑ χ, ‖raw (fiber (f-g) f t) χ‖^4
  let B := ∑ t,∑ χ, ‖raw (fiber g (f-g) t) χ‖^4
  have he : (s.card:ℝ)*δ^4 ≤ 8*(A+B) := by
    refine hm.trans ?_
    unfold A B
    rw [←sum_add_distrib,Finset.mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [←sum_add_distrib,Finset.mul_sum]
    refine sum_le_sum fun χ _ => ?_
    rw [error_split]
    exact fourth_pair _ _
  have h₁ : A^2 ≤ (Fintype.card G:ℝ)^2 * (cube (f-g) * cube f) := fiber_fourth _ _
  have h₂ : B^2 ≤ (Fintype.card G:ℝ)^2 * (cube g * cube (f-g)) := fiber_fourth _ _
  nlinarith only [h₁,h₂,sq_pair A B,pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ s.card*δ^4) he 2]
end
end GoldbachTransfer

#print axioms GoldbachTransfer.parseval
#print axioms GoldbachTransfer.fourth
#print axioms GoldbachTransfer.fiber_identity
#print axioms GoldbachTransfer.fiber_fourth
#print axioms GoldbachTransfer.outliers
