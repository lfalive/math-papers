import Mathlib.Analysis.MeanInequalities
import DigitMass
import DigitSelect
namespace DigitWindow
open Finset

theorem finite_holder {α ι : Type} (a : Finset α) (s : Finset ι) (hs : 0 < s.card)
    (f : α → ℝ) (g : ι → α → ℝ) (B : ι → ℝ)
    (hf : ∀ x ∈ a, 0 ≤ f x) (hg : ∀ i ∈ s, ∀ x ∈ a, 0 ≤ g i x)
    (hb : ∀ i ∈ s, 0 < B i) (h : ∀ i ∈ s, ∑ x ∈ a, g i x ≤ B i)
    (hh : ∀ x ∈ a, f x ^ s.card ≤ ∏ i ∈ s, g i x) :
    (∑ x ∈ a, f x)^s.card ≤ ∏ i ∈ s, B i := by
  let n : ℝ := s.card
  have hn : 0 < n := Nat.cast_pos.mpr hs
  have hw : 0 < ∏ i ∈ s, B i := prod_pos hb
  let W := (∏ i ∈ s, B i) ^ n⁻¹
  have hw' : 0 < W := Real.rpow_pos_of_pos hw _
  have he : W ^ s.card = ∏ i ∈ s, B i :=
    Real.rpow_inv_natCast_pow hw.le hs.ne'
  let v := fun i x => g i x / B i
  have hx (x : α) (hxa : x ∈ a) : f x / W ≤ (∑ i ∈ s, v i x) / n := by
    have hv : (f x / W)^s.card ≤ ∏ i ∈ s, v i x := by
      unfold v
      rw [prod_div_distrib, div_pow, he]
      exact div_le_div_of_nonneg_right (hh x hxa) hw.le
    have hj := Real.geom_mean_le_arith_mean s (fun _ => 1) (fun i => v i x)
      (by intros;exact zero_le_one) (by simpa using hs)
      (fun i hi => div_nonneg (hg i hi x hxa) (hb i hi).le)
    simp only [Real.rpow_one,one_mul,sum_const,nsmul_eq_mul,mul_one] at hj
    have hz := Real.rpow_le_rpow (pow_nonneg (div_nonneg (hf x hxa) hw'.le) _) hv
      (inv_nonneg.mpr hn.le)
    rw [Real.pow_rpow_inv_natCast (div_nonneg (hf x hxa) hw'.le) hs.ne'] at hz
    exact le_trans hz hj
  have ht := sum_le_sum hx
  rw [← sum_div,← sum_div,sum_comm (s:=a)] at ht
  have hp : (∑ i ∈ s, ∑ x ∈ a, v i x) ≤ n := by
    calc
      _ ≤ ∑ _i ∈ s, (1 : ℝ) := by
        apply sum_le_sum
        intro i hi
        unfold v
        rw [← sum_div]
        exact (div_le_one (hb i hi)).mpr (h i hi)
      _ = n := by simp [n]
  have ha : ∑ x ∈ a, f x ≤ W := (div_le_one hw').mp
    (ht.trans ((div_le_one hn).mpr hp))
  rw [← he]
  exact pow_le_pow_left₀ (sum_nonneg hf) ha _

#print axioms finite_holder
end DigitWindow
