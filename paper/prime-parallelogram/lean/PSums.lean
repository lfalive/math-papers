import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! A lower bound for the elementary squarefree harmonic weight in a progression. -/
noncomputable section

namespace PrimeLaw.Sift
open Finset

def box (z a : ℕ) := (Icc 1 z).filter (fun d => Nat.Coprime d a)
def sqbox (z a : ℕ) := (box z a).filter Squarefree
def vol (z a : ℕ) : ℝ := ∑ i ∈ box z a, (i : ℝ)⁻¹
def mass (z a : ℕ) : ℝ := ∑ i ∈ sqbox z a, (i : ℝ)⁻¹

lemma mem_box {z a x : ℕ} : x ∈ box z a ↔ (1 ≤ x ∧ x ≤ z) ∧ x.Coprime a := by
  simp [box]

lemma mem_sqbox {z a x : ℕ} :
    x ∈ sqbox z a ↔ ((1 ≤ x ∧ x ≤ z) ∧ x.Coprime a) ∧ Squarefree x := by
  simp [sqbox, mem_box]

lemma mass_one {z : ℕ} (hz : 1 ≤ z) (a : ℕ) : 1 ≤ mass z a := by
  have h : 1 ∈ sqbox z a := by simp [mem_sqbox,hz]
  simpa [mass] using single_le_sum (f:=fun i : ℕ => (i : ℝ)⁻¹) (fun i _ => by positivity) h

lemma mass_card (z a : ℕ) : (sqbox z a).card ≤ z := by
  have h : sqbox z a ⊆ Icc 1 z := fun _ h => mem_Icc.mpr (mem_sqbox.mp h).1.1
  simpa using card_le_card h

lemma vol_nonneg (z a : ℕ) : 0 ≤ vol z a := sum_nonneg fun i _ => by positivity

lemma sift_prime {p : ℕ} (hp : p.Prime) (z a : ℕ) :
    (1-(p:ℝ)⁻¹)*vol z a ≤ vol z (a*p) := by
  have he : box z (a*p) = (box z a).filter (fun i => ¬ p ∣ i) := by
    ext i
    rw [mem_box,mem_filter,mem_box,Nat.coprime_mul_iff_right, Nat.coprime_comm (n:=i) (m:=p),
      hp.coprime_iff_not_dvd]
    simp only [and_assoc]
  let t := (box z a).filter (fun i => p ∣ i)
  have hm : t ⊆ (box z a).image (fun i => p*i) := by
    intro i hi
    obtain ⟨h, d⟩ := mem_filter.mp hi
    obtain ⟨⟨hl, hu⟩, hc⟩ := mem_box.mp h
    obtain ⟨k,rfl⟩ := d
    have hd : k ∣ p*k := dvd_mul_left k p
    have hk : 0 < k := Nat.pos_of_dvd_of_pos hd hl
    exact mem_image.mpr ⟨k,mem_box.mpr ⟨⟨hk,(Nat.le_of_dvd hl hd).trans hu⟩,hc.of_dvd_left hd⟩,rfl⟩
  have hs : (∑ i ∈ t, (i:ℝ)⁻¹) ≤ (p:ℝ)⁻¹ * vol z a := by
    refine (sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ => by positivity)).trans ?_
    refine (sum_image_le_of_nonneg (fun _ _ => by positivity)).trans ?_
    simp [vol,mul_sum,mul_comm]
  have hv : (∑ i ∈ t, (i:ℝ)⁻¹) + vol z (a*p) = vol z a := by
    unfold vol
    rw [he]
    exact sum_filter_add_sum_filter_not _ (fun i => p ∣ i) _
  linarith only [hs,hv]

lemma square_tail (n : ℕ) : (∑ i ∈ Icc 1 n, ((i:ℝ)^2)⁻¹) ≤ 2 := by
  have aux (k : ℕ) :
      (∑ i ∈ Icc 1 (k+1), ((i:ℝ)^2)⁻¹) ≤ 2 - ((k:ℝ)+1)⁻¹ := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [sum_Icc_succ_top (by omega)]
      push_cast
      have h : (((k:ℝ)+1+1)^2)⁻¹ ≤ ((k:ℝ)+1)⁻¹ - ((k:ℝ)+1+1)⁻¹ := by
        field_simp
        nlinarith
      linarith
  cases n with
  | zero => simp
  | succ n => exact (aux n).trans (sub_le_self _ (by positivity))

lemma vol_le_mass (z a : ℕ) : vol z a ≤ 2*mass z a := by
  let s := Icc 1 z ×ˢ sqbox z a
  let F := fun ij : ℕ × ℕ => ij.1^2 * ij.2
  have h : box z a ⊆ s.image F := by
    intro i hi
    obtain ⟨⟨hl,hu⟩,hc⟩ := mem_box.mp hi
    obtain ⟨u,v,_,_,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hl
    have hv : v ∣ i := he ▸ dvd_mul_of_dvd_left (dvd_pow_self v (by decide : 2 ≠ 0)) u
    have hu' : u ∣ i := he ▸ dvd_mul_left _ _
    refine mem_image.mpr ⟨(v,u),mem_product.mpr ⟨mem_Icc.mpr ⟨by assumption,
      (Nat.le_of_dvd hl hv).trans hu⟩, mem_sqbox.mpr ⟨⟨⟨by assumption,
      (Nat.le_of_dvd hl hu').trans hu⟩,hc.of_dvd_left hu'⟩,hs⟩⟩,he⟩
  unfold vol
  refine (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)).trans ?_
  refine (sum_image_le_of_nonneg (fun _ _ => by positivity)).trans ?_
  rw [show s = _ from rfl, sum_product]
  have hm : 0 ≤ mass z a := sum_nonneg fun _ _ => by positivity
  calc
    _ = (∑ i ∈ Icc 1 z, ((i:ℝ)^2)⁻¹) * mass z a := by
      simp only [F, Nat.cast_mul, Nat.cast_pow, mul_inv, mass, sum_mul, mul_sum]
      exact sum_comm
    _ ≤ _ := mul_le_mul_of_nonneg_right (square_tail z) hm

lemma vol_log (z : ℕ) : Real.log ((z:ℝ)+1) ≤ vol z 1 := by
  simpa [vol,box,harmonic_eq_sum_Icc] using log_add_one_le_harmonic z

lemma vol_share {p k : ℕ} (hp : p.Prime) (h : k ≤ p) (hk : 0 < k) (z a : ℕ) :
    (1-(k:ℝ)⁻¹)*vol z a ≤ vol z (a*p) := by
  refine le_trans ?_ (sift_prime hp z a)
  have ht : (p:ℝ)⁻¹ ≤ (k:ℝ)⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left ht _) (vol_nonneg _ _)

theorem mass_four {p : ℕ} (hp : p.Prime) (z : ℕ) :
    Real.log ((z:ℝ)+1) ≤ 4 * mass z p := by
  have h := vol_share hp hp.two_le (by decide) z 1
  norm_num at h
  linarith only [vol_log z,h,vol_le_mass z p]

theorem mass_twelve {p l : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (hl : l.Prime) (z : ℕ) :
    Real.log ((z:ℝ)+1) ≤ 12 * mass z (2*l*p) := by
  have h := vol_share Nat.prime_two (le_refl _) (by decide) z 1
  have h' := vol_share hl hl.two_le (by decide) z 2
  have h'' := vol_share hp h3 (by decide) z (2*l)
  norm_num at h h' h''
  linarith only [vol_log z,h,h',h'',vol_le_mass z (2*l*p)]

end PrimeLaw.Sift
