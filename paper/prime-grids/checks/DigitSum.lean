import DigitGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
open Finset
noncomputable section
namespace GridFrequency
variable {B T : ℕ} {α P : ℝ} (Q : ℕ → ℕ)

def bill (P : ℝ) (d m : ℕ) : ℝ := 1 / (d * max P (m:ℝ))^2

theorem unit (hp : 0 < P) (m : ℕ) :
    1 / (max P ((m+1:ℕ):ℝ))^2 ≤ 4 * (1/(P+m)-1/(P+(m+1:ℕ))) := by
  push_cast
  have h₁ : 0 < max P ((m:ℝ)+1) := lt_of_lt_of_le hp (le_max_left ..)
  field_simp
  have ha : P+m+1 ≤ 2*max P (m+1:ℝ) := by
    linarith only [le_max_left P (m+1:ℝ),le_max_right P (m+1:ℝ)]
  nlinarith only [sq_le_sq₀ (by positivity : (0:ℝ) ≤ P+m+1)
    (by positivity : (0:ℝ) ≤ 2*max P (m+1:ℝ)) |>.mpr ha,
    hp,Nat.cast_nonneg (α:=ℝ) m]

theorem one_class (hp : 0 < P) (d : ℕ) (hd : 0 < d) (T : ℕ) :
    (∑ m ∈ range T, (d:ℝ) * bill P d (m+1)) ≤ 4/P * 1/d := by
  let g := fun m : ℕ => 1/(P+m)
  calc
    _ ≤ 4/d * ∑ m ∈ range T, (g m - g (m+1)) := by
      rw [mul_sum]
      apply sum_le_sum
      intro m _
      have he := mul_le_mul_of_nonneg_left (unit hp m) (by positivity : 0 ≤ 1/(d:ℝ))
      unfold g bill
      convert he using 1 <;> field_simp
    _ ≤ 4/d * g 0 := by
      rw [sum_range_sub']
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sub_le_self _ (by unfold g;positivity)
    _ = _ := by simp [g,div_eq_mul_inv,mul_comm,mul_left_comm]

theorem square_sum (hb : 0 < B) (hp : ∀ h < B, 0 < Q h)
    (hu : ∀ h < B, Q h ≤ T) (hP : 0 < P)
    (hf : ∀ h < B, ∃ a : ℤ, |Q h*α + Q h*h - B*a| ≤ 1/3) :
    (∑ h ∈ range B, bill P (tag Q B h).1 ((tag Q B h).2+1)) ≤
      4/P * ∑ d ∈ B.divisors, 1/(d:ℝ) := by
  apply le_trans (groups Q hb hp hu hf (bill P) (by intros;unfold bill;positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  rw [← mul_div_assoc]
  exact one_class hP d (Nat.pos_of_mem_divisors hd) T

theorem energy (hb : 0 < B) (hp : ∀ h < B, 0 < Q h)
    (hu : ∀ h < B, Q h ≤ T) (hP : 0 < P)
    (hf : ∀ h < B, ∃ a : ℤ, |Q h*α + Q h*h - B*a| ≤ 1/3)
    (S : ℕ → ℝ) (X E : ℝ)
    (hs : ∀ h < B, |S h| ≤ E+X/((tag Q B h).1 * max P (((tag Q B h).2:ℝ)+1))) :
    (∑ h ∈ range B, (S h)^2) ≤ 2 * B * E^2 +
      8 * X^2 / P * ∑ d ∈ B.divisors, 1/(d:ℝ) := by
  let w := fun h => bill P (tag Q B h).1 ((tag Q B h).2+1)
  apply le_trans (b:=∑ h ∈ range B, (2*E^2+2*X^2*w h))
  · apply sum_le_sum
    intro h hh
    have h₁ := hs h (mem_range.mp hh)
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    rw [sq_abs] at h₂
    apply le_trans h₂
    simp only [w,bill,Nat.cast_add,Nat.cast_one]
    have := sq_nonneg (E-X/((tag Q B h).1 * max P (((tag Q B h).2:ℝ)+1)))
    rw [sub_sq,div_pow] at this
    rw [add_sq,div_pow]
    simp only [div_eq_mul_inv]
    simp only [div_eq_mul_inv] at this
    linarith only [this]
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  have hg := mul_le_mul_of_nonneg_left (square_sum Q hb hp hu hP hf)
    (by positivity : 0 ≤ 2*X^2)
  unfold w
  simp only [div_eq_mul_inv] at hg ⊢
  linarith only [hg]

#print axioms energy
#print axioms unit
#print axioms one_class
#print axioms square_sum
end GridFrequency
