import Mathlib

/- One periodic differencing step with two independent translate parameters. -/
namespace SymbolShifts
open Finset
variable {ι : Type*}

noncomputable def shifted (I : Finset ℤ) (f : ℤ → ℝ) (a u : ℤ) : ℝ :=
  if u + a ∈ I then f (u+a) else 0

theorem translate (I B : Finset ℤ) (f g : ℤ → ℝ) (a : ℤ)
    (space : ∀ x ∈ I, x-a ∈ B) (per : ∀ u, g (u+a) = g u) :
    ∑ u ∈ B, g u * shifted I f a u = ∑ x ∈ I, g x * f x := by
  simp only [shifted,mul_ite,mul_zero,← sum_filter]
  refine sum_bij (fun u _ => u+a) ?_ ?_ ?_ ?_
  · exact fun u hu => (mem_filter.mp hu).2
  · intro u _ v _ eq
    omega
  · intro x hx
    exact ⟨x-a,mem_filter.mpr ⟨space x hx,by simpa using hx⟩,by omega⟩
  · intro u _
    rw [per]

theorem two_translates (I B : Finset ℤ) (f g : ℤ → ℝ) (J : Finset ι) (a : ι → ℤ)
    (space : ∀ h ∈ J, ∀ x ∈ I, x-a h ∈ B)
    (per : ∀ h ∈ J, ∀ u, g (u+a h) = g u)
    (unit : ∀ u ∈ B, |g u| ≤ 1) :
    ((J.card : ℝ) * ∑ x ∈ I, g x * f x)^2 ≤
      (B.card : ℝ) * ∑ h ∈ J, ∑ k ∈ J,
        |∑ u ∈ B, shifted I f (a h) u * shifted I f (a k) u| := by
  let F (u : ℤ) (h : ι) := shifted I f (a h) u
  have reindex : (J.card : ℝ) * ∑ x ∈ I, g x * f x =
      ∑ u ∈ B, g u * ∑ h ∈ J, F u h := by
    calc
      _ = ∑ _ ∈ J, ∑ x ∈ I, g x * f x := by rw [sum_const,nsmul_eq_mul]
      _ = ∑ h ∈ J, ∑ u ∈ B, g u * F u h := sum_congr rfl fun h hh =>
        (translate I B f g _ (space h hh) (per h hh)).symm
      _ = _ := by rw [sum_comm]; simp_rw [mul_sum]
  have norm : ∑ u ∈ B, g u ^ 2 ≤ (B.card : ℝ) := by
    calc
      _ ≤ ∑ _ ∈ B, (1:ℝ) := by
        apply sum_le_sum
        intro u hu
        simpa using sq_le_sq' (abs_le.mp (unit u hu)).1 (abs_le.mp (unit u hu)).2
      _ = _ := by simp
  rw [reindex]
  refine (sum_mul_sq_le_sq_mul_sq B g (fun u => ∑ h ∈ J, F u h)).trans ?_
  refine mul_le_mul norm ?_ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  simp_rw [sq,sum_mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro h _
  rw [sum_comm]
  exact sum_le_sum fun k _ => le_abs_self _

#print axioms translate
#print axioms two_translates
end SymbolShifts
