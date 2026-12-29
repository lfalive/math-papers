import MidFiber

namespace GoldbachTransfer
open Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G]

def hat (f : G → ℝ) (χ : AddChar G ℂ) : ℂ := raw f χ / Fintype.card G

lemma inversion (h : G → ℝ) (a : G) :
    ∑ χ : AddChar G ℂ, χ a * hat h (-χ) = (h a:ℂ) := by
  have hn : (Fintype.card G:ℂ) ≠ 0 := NeZero.ne _
  simp only [hat,←mul_div_assoc,←sum_div]
  rw [div_eq_iff hn]
  unfold raw
  simp only [mul_sum,AddChar.neg_apply]
  rw [sum_comm]
  have ht : ∀ t : G,(∑ χ : AddChar G ℂ,χ a * ((h t:ℂ)*χ (-t))) =
      (h t:ℂ) * if a-t=0 then (Fintype.card G:ℂ) else 0 := by
    intro t
    rw [← AddChar.sum_apply_eq_ite,mul_sum]
    refine sum_congr rfl ?_
    intro χ _
    rw [sub_eq_add_neg,AddChar.map_add_eq_mul]
    ring
  simp_rw [ht,sub_eq_zero]
  simp

def triple (f g h : G → ℝ) : ℝ := ∑ x,∑ y,f x*g y*h (x+y)

lemma triple_raw (f g h : G → ℝ) :
    (triple f g h:ℂ) = ∑ χ,raw f χ * raw g χ * hat h (-χ) := by
  rw [triple,sum_comm]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,raw,mul_sum,sum_mul]
  symm
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro y _
  rw [←inversion h (y+x),mul_sum]
  refine sum_congr rfl ?_
  intro χ _
  rw [AddChar.map_add_eq_mul]
  ring

lemma triple_hat (f g h : G → ℝ) :
    (triple f g h:ℂ) = (Fintype.card G:ℂ)^2 * ∑ χ,hat f χ * hat g χ * hat h (-χ) := by
  have hn : (Fintype.card G:ℂ) ≠ 0 := NeZero.ne _
  rw [triple_raw,mul_sum]
  refine sum_congr rfl ?_
  intro χ _
  unfold hat
  field_simp

def moment (x : ℝ) := x^2 * Real.sqrt x

lemma moment_nn (x : ℝ) : 0 ≤ moment x := by unfold moment;positivity

lemma pointwise {x y z η : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (he : 0 ≤ η) (h : z ≤ η^2) :
    x*y*z ≤ η*(moment x + moment y + moment z) := by
  let m := max (max x y) z
  have hx' : x ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hy' : y ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hz' : z ≤ m := le_max_right _ _
  have hm : moment m ≤ moment x+moment y+moment z := by
    have h₁ := moment_nn x
    have h₂ := moment_nn y
    have h₃ := moment_nn z
    unfold m
    cases max_choice (max x y) z with
    | inl hq =>
      rw [hq]
      rcases max_choice x y with hxy|hyx
      · rw [hxy];linarith
      rw [hyx];linarith
    | inr hq => rw [hq];linarith
  have hs : Real.sqrt z ≤ η := (Real.sqrt_le_iff).mpr ⟨he,h⟩
  calc
    _ = x*y*(Real.sqrt z*Real.sqrt z) := by rw [Real.mul_self_sqrt hz]
    _ ≤ m*m*(η*Real.sqrt m) := by gcongr
    _ = η*moment m := by unfold moment;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm he

def spectrum (f : G → ℝ) := ∑ χ,moment ‖hat f χ‖

theorem triple_bound (f g h : G → ℝ) {η : ℝ} (he : 0 ≤ η)
    (hsmall : ∀ χ,‖hat h χ‖ ≤ η^2) :
    |triple f g h| ≤ (Fintype.card G:ℝ)^2 * (η*(spectrum f + spectrum g + spectrum h)) := by
  have hn : (∑ χ,moment ‖hat h (-χ)‖) = spectrum h :=
    Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  rw [←Real.norm_eq_abs,←Complex.norm_real,triple_hat,norm_mul,norm_pow,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [←hn,spectrum,spectrum,←sum_add_distrib,←sum_add_distrib,mul_sum]
  apply le_trans (norm_sum_le _ _)
  refine sum_le_sum fun χ _ => ?_
  rw [norm_mul,norm_mul]
  exact pointwise (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) he (hsmall _)

theorem mix (f g h I : G → ℝ) {η : ℝ} (he : 0 ≤ η)
    (hsmall : ∀ χ,‖hat (h-I) χ‖ ≤ η^2)
    (hflat : ∀ x y,f x ≠ 0 → g y ≠ 0 → I (x+y)=1) :
    (∑ x,f x)*(∑ y,g y) - (Fintype.card G:ℝ)^2 *
      (η*(spectrum f+spectrum g+spectrum (h-I))) ≤ triple f g h := by
  have ht : triple f g (h-I) = triple f g h - (∑ x,f x)*(∑ y,g y) := by
    unfold triple
    rw [sum_mul,←sum_sub_distrib]
    refine sum_congr rfl ?_
    intro x _
    rw [mul_sum,←sum_sub_distrib]
    refine sum_congr rfl ?_
    intro y _
    rw [Pi.sub_apply,mul_sub]
    by_cases hx : f x=0
    · simp [hx]
    by_cases hy : g y=0
    · simp [hy]
    rw [hflat _ _ hx hy,mul_one]
  have hu := (abs_le.mp (triple_bound f g (h-I) he hsmall)).1
  rw [ht] at hu
  linarith only [hu]

end
end GoldbachTransfer

#print axioms GoldbachTransfer.triple_hat
#print axioms GoldbachTransfer.pointwise
#print axioms GoldbachTransfer.triple_bound
#print axioms GoldbachTransfer.mix
