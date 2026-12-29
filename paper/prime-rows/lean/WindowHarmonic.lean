import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace PrimeRows.Amplifier
open Finset
open scoped Classical
noncomputable section

def hs (U : ℕ) := ∑ n ∈ Icc 1 U, (n:ℝ)⁻¹
def sf (U : ℕ) := (Icc 1 U).filter Squarefree

theorem invsq (U : ℕ) (hu : 0 < U) :
    ∑ n ∈ Icc 1 U, ((n:ℝ)^2)⁻¹ ≤ 2 - (U:ℝ)⁻¹ := by
  induction U,hu using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n+1),
        sum_insert (by simp)]
    push_cast
    have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
    have hh : (((n:ℝ)+1)^2)⁻¹ ≤ (n:ℝ)⁻¹-((n:ℝ)+1)⁻¹ := by
      field_simp
      linarith
    linarith only [ih,hh]

theorem harmonic_split (U : ℕ) (hu : 0 < U) :
    hs U ≤ 2 * ∑ m ∈ sf U, (m:ℝ)⁻¹ := by
  let D := Icc 1 U ×ˢ sf U
  let f (x : ℕ × ℕ) := x.1^2 * x.2
  have h : Icc 1 U ⊆ D.image f := by
    intro n hn
    obtain ⟨hp,hb⟩ := mem_Icc.mp hn
    obtain ⟨a,b,ha,hb',he,hs⟩ := Nat.sq_mul_squarefree_of_pos hp
    have ha' : a ≤ U := (Nat.le_mul_of_pos_left _ (pow_pos hb' 2)).trans (he.trans_le hb)
    have hb'' : b ≤ U := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      ((Nat.le_mul_of_pos_right _ ha).trans (he.trans_le hb))
    exact mem_image.mpr ⟨(b,a),mem_product.mpr ⟨mem_Icc.mpr ⟨hb',hb''⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,ha'⟩,hs⟩⟩,he⟩
  have h₁ := sum_le_sum_of_subset_of_nonneg (f:=fun (n : ℕ) => (n:ℝ)⁻¹) h (fun _ _ _ => by positivity)
  apply le_trans h₁
  apply le_trans (sum_image_le_of_nonneg (fun n _ => by positivity))
  simp only [D,f,sum_product,Nat.cast_mul,Nat.cast_pow,mul_inv,← mul_sum,← sum_mul]
  exact mul_le_mul_of_nonneg_right ((invsq U hu).trans (sub_le_self _ (by positivity)))
    (sum_nonneg fun _ _ => by positivity)

theorem upper (U : ℕ) : hs U ≤ U := by
  have hv : (U:ℝ) = ∑ _ ∈ Icc 1 U, (1:ℝ) := by simp [Nat.card_Icc]
  unfold hs
  conv => rhs;rw [hv]
  exact sum_le_sum fun n hn => inv_le_one_of_one_le₀ (by exact_mod_cast (mem_Icc.mp hn).1)

theorem lower (U : ℕ) : Real.log ((U:ℝ)+1) ≤ hs U := by
  simpa only [hs,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
    Nat.cast_add,Nat.cast_one] using log_add_one_le_harmonic U

#print axioms harmonic_split
#print axioms lower
end
end PrimeRows.Amplifier
