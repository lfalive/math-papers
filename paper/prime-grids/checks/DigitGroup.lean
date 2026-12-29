import DigitAliases
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
open Finset
open scoped Classical
namespace GridFrequency
variable {B T : ℕ} {α : ℝ} (Q : ℕ → ℕ)

def tag (B h : ℕ) := (B.gcd (Q h), Q h / (B.gcd (Q h)) - 1)

theorem recover (h : ℕ) (hb : 0 < B) (hp : 0 < Q h) :
    (tag Q B h).1 * ((tag Q B h).2+1) = Q h := by
  have h₁ : 0 < B.gcd (Q h) := Nat.gcd_pos_of_pos_left _ hb
  have h₂ : 0 < Q h / (B.gcd (Q h)) :=
    Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_right ..)) h₁
  unfold tag
  simp only [Nat.sub_add_cancel h₂, Nat.mul_div_cancel' (Nat.gcd_dvd_right B (Q h))]

theorem groups (hb : 0 < B) (hp : ∀ h < B, 0 < Q h)
    (hu : ∀ h < B, Q h ≤ T)
    (hf : ∀ h < B, ∃ a : ℤ, |Q h*α + Q h*h - B*a| ≤ 1/3)
    (w : ℕ → ℕ → ℝ) (hw : ∀ d m, 0 ≤ w d m) :
    ∑ h ∈ range B, w (tag Q B h).1 ((tag Q B h).2+1) ≤
    ∑ d ∈ B.divisors, ∑ m ∈ range T, (d:ℝ) * w d (m+1) := by
  have hm : ∀ h ∈ range B, tag Q B h ∈ B.divisors ×ˢ range T := by
    intro h h'
    have hh := mem_range.mp h'
    apply mem_product.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hb.ne'⟩, mem_range.mpr ?_⟩
    change Q h / _ - 1 < T
    have hp₁ := hp h hh
    have hu₁ := hu h hh
    have := Nat.div_le_self (Q h) (B.gcd (Q h))
    omega
  rw [← sum_fiberwise_of_maps_to hm, sum_product]
  apply sum_le_sum
  intro d _
  apply sum_le_sum
  intro m _
  let S := (range B).filter fun h => tag Q B h = (d,m)
  have hc : S.card ≤ d := by
    by_cases hn : S.Nonempty
    · have aux (h) (hh : h ∈ S) : Q h = d*(m+1) := by
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hh
        have he := recover Q h hb (hp h (mem_range.mp h₁))
        rw [h₂] at he
        exact he.symm
      obtain ⟨x,hx⟩ := hn
      have hd : B.gcd (d*(m+1)) = d := by
        rw [← aux x hx]
        exact congrArg Prod.fst (mem_filter.mp hx).2
      apply le_trans _ hd.le
      apply count (α:=α) S hb (fun _ hh => mem_range.mp (mem_filter.mp hh).1)
      intro h hh
      rw [← aux h hh]
      exact hf _ (mem_range.mp (mem_filter.mp hh).1)
    simp [not_nonempty_iff_eq_empty.mp hn]
  apply le_trans (b:=∑ _h ∈ S, w d (m+1))
  · apply sum_le_sum
    intro h hh
    rw [(mem_filter.mp hh).2]
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hw _ _)

#print axioms recover
#print axioms groups
end GridFrequency
