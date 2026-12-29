import WindowShift
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace PrimeRows.Amplifier
noncomputable section

variable {N H Y : ℕ} {T : Finset ℕ} {ι : Type} [Fintype ι]

theorem vector (S : Sharp) (hh : 1 ≤ H) (hy : 1 ≤ Y) (hY : Y^2 ≤ H)
    (ht : T ⊆ Ioc N (N+H)) (a : ℕ → EuclideanSpace ℂ ι) :
    (∑ z ∈ grid Y, ‖∑ n ∈ T, z^n • a n‖^2) ≤ 2*(H:ℝ)*∑ n ∈ T, ‖a n‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul]
  rw [sum_comm,sum_comm (s:=T),mul_sum]
  apply sum_le_sum
  intro i _
  simpa only [mul_comm] using shifted S hh hy hY ht (fun n => a n i)

abbrev Space (P : Finset ℕ) := EuclideanSpace ℂ (↥P)
def test (P : Finset ℕ) (z : ℂ) : Space P :=
  WithLp.toLp 2 (fun p : ↥P => conj ((z⁻¹)^p.val))
def reflected (P Q : Finset ℕ) (n : ℕ) : Space P :=
  WithLp.toLp 2 (fun p : ↥P => if n-p.val ∈ Q then (1:ℂ) else 0)

theorem length (P : Finset ℕ) {z : ℂ} (hz : z ∈ grid Y) : ‖test P z‖^2 = P.card := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [test,norm_pow,unit hz]

theorem apply_test (P Q : Finset ℕ) (z : ℂ) (n : ℕ) :
    ⟪test P z,reflected P Q n⟫_ℂ = ∑ p ∈ P with n-p ∈ Q, (z⁻¹)^p := by
  simp only [PiLp.inner_apply,test,reflected,RCLike.inner_apply,
    starRingEnd_apply,star_star,ite_mul,one_mul,zero_mul]
  rw [sum_filter]
  exact sum_coe_sort P (fun p => if n-p ∈ Q then (z⁻¹)^p else 0)

#print axioms vector
#print axioms apply_test
end
end PrimeRows.Amplifier
