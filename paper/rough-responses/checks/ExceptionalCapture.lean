import RowCapture
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
open Finset Real
namespace RoughResponse
open PrimeRows
variable {ι : Type} (s : Finset ι) (v f g : ι → ℂ) {C D t : ℝ}

theorem error_control (hf : Control s (fun x => ‖f x‖^2) D)
    (hg : Control s (fun x => ‖g x‖^2) D) :
    Control s (fun x => ‖f x-g x‖^2) (4*D) := by
  intro u hu hn
  apply le_trans (b:=(∑ x ∈ u, (2*‖f x‖^2 + 2*‖g x‖^2)))
  · apply sum_le_sum
    intro i _
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ..) 2)
    linarith only [sq_nonneg (‖f i‖-‖g i‖)]
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [hf u hu hn,hg u hu hn]

theorem energy (hc : 0 ≤ C) (hd : 1 ≤ D) (ht : 0 < t) (ht' : t ≤ 1)
    (hs : ∀ x ∈ s, ‖f x-g x‖ ≤ t)
    (hv : Control s (fun x => ‖v x‖^2) C)
    (hf : Control s (fun x => ‖f x‖^2) D)
    (hg : Control s (fun x => ‖g x‖^2) D) :
    ∑ x ∈ s, ‖v x‖^2 * ‖f x-g x‖^2 ≤
    t^2 * (C * (4 * log (4*D/t^2) + 16)) := by
  let b := fun x => ‖f x-g x‖^2/t^2
  have hb (x) (hx : x ∈ s) : 0 ≤ b x ∧ b x ≤ 1 := by
    exact ⟨div_nonneg (sq_nonneg _) (sq_nonneg _),
      (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (norm_nonneg _) (hs x hx) _)⟩
  have hh : Control s b (4*D/t^2) := by
    intro u hu hn
    rw [div_mul_eq_mul_div]
    simp only [b,div_eq_mul_inv,← sum_mul]
    exact mul_le_mul_of_nonneg_right (error_control s f g hf hg u hu hn) (by positivity)
  have hu : 1 ≤ 4*D/t^2 := (one_le_div (by positivity)).mpr (by nlinarith)
  have hw := capture s (fun x => ‖v x‖^2) b C _ (fun _ _ => sq_nonneg _) hb hc hu hv hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hw (sq_nonneg t))
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  simp only [b]
  apply le_of_eq
  field_simp

#print axioms error_control
#print axioms energy
end RoughResponse
