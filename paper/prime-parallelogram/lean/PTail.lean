import PSums
import Mathlib.Data.Nat.Log

/-! Reciprocal cost of excluding the smallest high prime power at each prime. -/

noncomputable section
namespace PrimeLaw.Sift
open Finset

def modulus (r : ℕ) : ℕ := r ^ max 2 (Nat.log r 10000 + 1)

lemma modulus_sq {r : ℕ} (hr : r.Prime) : r^2 ≤ modulus r :=
  Nat.pow_le_pow_right hr.pos (le_max_left _ _)

lemma modulus_high {r : ℕ} (hr : r.Prime) : 10000 < modulus r :=
  (Nat.lt_pow_succ_log_self hr.one_lt 10000).trans_le
    (Nat.pow_le_pow_right hr.pos (le_max_right _ _))

lemma modulus_pos {r : ℕ} (hr : r.Prime) : 0 < modulus r := lt_trans (by decide) (modulus_high hr)

lemma modulus_dvd {r e : ℕ} (he : 2 ≤ e) (h : 10000 < r^e) : modulus r ∣ r^e :=
  Nat.pow_dvd_pow _ (max_le he (Nat.log_lt_of_lt_pow (by decide) h))

lemma odds_sum (n : ℕ) : (∑ j ∈ Ioc 49 n, ((2*(j:ℝ)+1)^2)⁻¹) ≤ 1/198 := by
  rcases le_total n 49 with h|h
  · simp [Ioc_eq_empty_of_le h]
  suffices (∑ j ∈ Ioc 49 n, ((2*(j:ℝ)+1)^2)⁻¹) ≤
      1/198 - 1/(2*(2*(n:ℝ)+1)) from this.trans (sub_le_self _ (by positivity))
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [sum_Ioc_succ_top hn]
    push_cast
    have hd : ((2*((n:ℝ)+1)+1)^2)⁻¹ ≤ 1/(2*(2*(n:ℝ)+1)) - 1/(2*(2*(n+1)+1)) := by
      field_simp
      nlinarith
    linarith only [hd,ih]

lemma all_sum {t : ℕ} (ht : 0 < t) (n : ℕ) :
    (∑ j ∈ Ioc t n, ((j:ℝ)^2)⁻¹) ≤ (t:ℝ)⁻¹ := by
  rcases le_total n t with h|h
  · rw [Ioc_eq_empty_of_le h, sum_empty]; positivity
  suffices (∑ j ∈ Ioc t n, ((j:ℝ)^2)⁻¹) ≤ (t:ℝ)⁻¹ - (n:ℝ)⁻¹ from
    this.trans (sub_le_self _ (by positivity))
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ioc_succ_top hn]
    push_cast
    have hp : 0 < n := by omega
    have hd : ((n+1:ℝ)^2)⁻¹ ≤ (n:ℝ)⁻¹ - (n+1:ℝ)⁻¹ := by
      field_simp
      linarith
    linarith only [hd,ih]

lemma sum_small (s : Finset ℕ) (h : ∀ r ∈ s, Nat.Prime r)
    (hu : ∀ r ∈ s, r ≤ 100) :
    (∑ r ∈ s, (modulus r:ℝ)⁻¹) ≤ 25/10000 := by
  have hf : s ⊆ (Icc 2 100).filter Nat.Prime := fun r hr =>
    mem_filter.mpr ⟨mem_Icc.mpr ⟨(h r hr).two_le, hu r hr⟩,h r hr⟩
  have hc : ((Icc 2 100).filter Nat.Prime).card = 25 := by decide +kernel
  have hd : (s.card:ℝ) ≤ 25 := by exact_mod_cast (card_le_card hf).trans_eq hc
  calc
    _ ≤ ∑ _r ∈ s, (10000:ℝ)⁻¹ := by
      apply sum_le_sum
      intro r hr
      exact inv_anti₀ (by norm_num) (by exact_mod_cast (modulus_high (h r hr)).le)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; linarith

lemma sum_large (s : Finset ℕ) (h : ∀ r ∈ s, Nat.Prime r)
    (hu : ∀ r ∈ s, ¬r ≤ 100) :
    (∑ r ∈ s, (modulus r:ℝ)⁻¹) ≤ 1/198 := by
  have odd (r : ℕ) (hr : r ∈ s) : r%2 = 1 :=
    (h r hr).eq_two_or_odd.resolve_left (by have := hu r hr; omega)
  refine le_trans ?_ (odds_sum (s.sup id))
  apply sum_le_sum_of_injOn (fun i => i / 2)
  · intro i hi j hj he
    have := odd i hi
    have := odd j hj
    change i/2 = j/2 at he
    omega
  · intro k hk
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hk
    have : r ≤ s.sup id := le_sup (f:=id) hr
    have := hu r hr
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro i hi
    have := odd i hi
    have hh : 2 * (i / 2) + 1 = i := by omega
    apply inv_anti₀ (by positivity)
    exact_mod_cast (show (2 * (i/2) + 1)^2 ≤ modulus i by rw [hh]; exact modulus_sq (h i hi))
  · intros; positivity

theorem cost (s : Finset ℕ) (h : ∀ r ∈ s, Nat.Prime r) :
    (∑ r ∈ s, (modulus r:ℝ)⁻¹) ≤ 1/128 := by
  rw [← sum_filter_add_sum_filter_not s (fun i => i ≤ 100)]
  refine le_trans (add_le_add
    (sum_small _ (fun i hi => h i (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2))
    (sum_large _ (fun i hi => h i (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2))) ?_
  norm_num

end PrimeLaw.Sift
