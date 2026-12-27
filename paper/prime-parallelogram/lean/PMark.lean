import PSieve
import PTail
import Mathlib.Data.Nat.Sqrt

/-! We discard at most two residue classes per prime. -/
noncomputable section
namespace PrimeLaw.Sift
open Finset

def primes (x m : ℕ) : Finset ℕ :=
  (Icc 2 (Nat.sqrt (2*x))).filter fun r => r.Prime ∧ r.Coprime m

def exceptions (x m a : ℕ) (f : ℕ → ℕ) : Finset ℕ :=
  (primes x m).biUnion fun r => pool x m a ∩ strip x (modulus r) (f r)

lemma properties {x m r : ℕ} (h : r ∈ primes x m) :
    r.Prime ∧ r.Coprime m ∧ r ≤ Nat.sqrt (2*x) :=
  ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2,(mem_Icc.mp (mem_filter.mp h).1).2⟩

lemma prime_card {x m : ℕ} {s : Finset ℕ} (h : s ⊆ primes x m) :
    s.card ≤ Nat.sqrt (2*x) := by
  have hi : s ⊆ Icc 1 (Nat.sqrt (2*x)) := fun _ hr =>
    mem_Icc.mpr ⟨(properties (h hr)).1.pos,(properties (h hr)).2.2⟩
  simpa using card_le_card hi

lemma weak_bound (x a : ℕ) {r : ℕ} (hr : r.Prime) :
    ((strip x (modulus r) a).card:ℝ) ≤ (x:ℝ) / modulus r + 1 := by
  have h := (abs_le.mp (strip_error (modulus_pos hr) x a)).2
  linarith only [h]

lemma exception_sum (x m a : ℕ) (f : ℕ → ℕ) :
    ((exceptions x m a f).card:ℝ) ≤
      ∑ r ∈ primes x m, ((pool x m a ∩ strip x (modulus r) (f r)).card:ℝ) := by
  unfold exceptions
  exact_mod_cast (card_biUnion_le (s:=primes x m)
    (t:=fun r => pool x m a ∩ strip x (modulus r) (f r)))

theorem crude (x m a : ℕ) (f : ℕ → ℕ) :
    ((exceptions x m a f).card:ℝ) ≤ (x:ℝ) / 128 + Nat.sqrt (2*x) := by
  refine (exception_sum x m a f).trans ?_
  calc
    _ ≤ ∑ r ∈ primes x m, ((x:ℝ) * (modulus r:ℝ)⁻¹ + 1) := by
      apply sum_le_sum
      intro r hr
      rw [← div_eq_mul_inv]
      refine le_trans ?_ (weak_bound x (f r) (properties hr).1)
      exact_mod_cast card_le_card inter_subset_right
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const,nsmul_eq_mul,mul_one,div_eq_mul_inv]
      apply add_le_add
      · have h := cost (primes x m) (fun _ h => (properties h).1)
        rw [one_div] at h
        exact mul_le_mul_of_nonneg_left h (by positivity)
      · exact_mod_cast prime_card (x:=x) (m:=m) (Subset.refl _)

def Controls (x m z : ℕ) (C : ℝ) : Prop :=
  ∀ r ∈ primes x m, ∀ c : ℕ, ((pool x (m*modulus r) c).card:ℝ) ≤
    C * x / (m:ℝ) / Real.log x * (modulus r:ℝ)⁻¹ + (z:ℝ)^4 + z

lemma prefix_bound {x m z a : ℕ} {C : ℝ} (hc : 0 ≤ C) (hx : 1 < x)
    (h : Controls x m z C) (f : ℕ → ℕ) (s : Finset ℕ) (hs : s ⊆ primes x m)
    (ht : ∀ r ∈ s, r ≤ z^2) :
    ∑ r ∈ s, ((pool x m a ∩ strip x (modulus r) (f r)).card:ℝ) ≤
    C * x / (m:ℝ) / Real.log x / 128 + (z:ℝ)^2 * (z^4+z) := by
  have hc' : s.card ≤ z^2 := by
    have hi : s ⊆ Icc 1 (z^2) := fun r hr => mem_Icc.mpr
      ⟨(properties (hs hr)).1.pos,ht r hr⟩
    simpa using card_le_card hi
  calc
    _ ≤ ∑ r ∈ s, (C * x / (m:ℝ) / Real.log x * (modulus r:ℝ)⁻¹ + ((z:ℝ)^4 + z)) := by
      apply sum_le_sum
      intro r hr
      have hco : m.Coprime (modulus r) := (properties (hs hr)).2.1.symm.pow_right _
      obtain ⟨b,hb⟩ := strip_mul hco x a (f r)
      have he : pool x m a ∩ strip x (modulus r) (f r) = pool x (m * modulus r) b := by
        unfold pool
        rw [← hb]
        ext
        simp only [mem_inter,mem_filter]
        tauto
      rw [he, ← add_assoc]
      exact h r (hs hr) b
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum,sum_const,nsmul_eq_mul,div_eq_mul_inv _ 128]
      have hl := Real.log_pos (by exact_mod_cast hx : (1:ℝ) < x)
      have hq := cost s (fun _ h' => (properties (hs h')).1)
      rw [one_div] at hq
      exact add_le_add (mul_le_mul_of_nonneg_left hq (by positivity))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (by positivity))

lemma suffix_bound {x m z a : ℕ} (hz : 0 < z) (f : ℕ → ℕ)
    (s : Finset ℕ) (hs : s ⊆ primes x m) (ht : ∀ r ∈ s, ¬ r ≤ z^2) :
    ∑ r ∈ s, ((pool x m a ∩ strip x (modulus r) (f r)).card:ℝ) ≤
      (x:ℝ) / (z:ℝ)^2 + Nat.sqrt (2*x) := by
  have hi : s ⊆ Ioc (z^2) (Nat.sqrt (2*x)) := fun r hr =>
    mem_Ioc.mpr ⟨lt_of_not_ge (ht r hr),(properties (hs hr)).2.2⟩
  calc
    _ ≤ ∑ r ∈ s, ((x:ℝ)*((r:ℝ)^2)⁻¹ + 1) := by
      apply sum_le_sum
      intro r hr
      have hp := (properties (hs hr)).1
      have hrp := hp.pos
      rw [← div_eq_mul_inv]
      refine le_trans ?_ ((weak_bound x (f r) hp).trans ?_)
      · exact_mod_cast card_le_card inter_subset_right
      · gcongr
        exact_mod_cast modulus_sq hp
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const,nsmul_eq_mul,mul_one,div_eq_mul_inv]
      have hq := all_sum (pow_pos hz 2) (Nat.sqrt (2*x))
      rw [Nat.cast_pow] at hq
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by exact_mod_cast prime_card hs)
      exact (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => by positivity)).trans hq

theorem combined {x m z : ℕ} {C : ℝ} (hc : 0 ≤ C) (hx : 1 < x) (hz : 0 < z)
    (h : Controls x m z C) (a : ℕ) (f : ℕ → ℕ) :
    ((exceptions x m a f).card:ℝ) ≤
      C*x/(m:ℝ)/Real.log x/128 + (z:ℝ)^2*(z^4+z) +
      ((x:ℝ)/(z:ℝ)^2 + Nat.sqrt (2*x)) := by
  refine (exception_sum x m a f).trans ?_
  rw [← sum_filter_add_sum_filter_not (primes x m) (fun r => r ≤ z^2)]
  exact add_le_add (prefix_bound hc hx h f _ (filter_subset _ _) (fun _ hr => (mem_filter.mp hr).2))
    (suffix_bound hz f _ (filter_subset _ _) (fun _ hr => (mem_filter.mp hr).2))

lemma control_one {x z : ℕ} (hx : 1 < x) (hz : 1 ≤ z) (hu : x < (z+1)^8) :
    Controls x 1 z 32 := by
  intro r hr c
  have hp := (properties hr).1
  have hk : Covers (1*modulus r) r := fun d hd =>
    Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_one_right d,hd.pow_right _⟩
  refine le_trans (estimate (Nat.mul_pos (by decide) (modulus_pos hp)) hk hz hu
    (Real.log_pos (by exact_mod_cast hx)) (mass_four hp z) (C:=32) (by norm_num) c) ?_
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

lemma control_even {x z m l : ℕ} (hx : 1 < x) (hz : 1 ≤ z) (hu : x < (z+1)^8)
    (hl : l.Prime) (hm : 0 < m) (he : 2 ∣ m) (hs : Covers m (2*l)) :
    Controls x m z 96 := by
  intro r hr c
  obtain ⟨hp,hco,_⟩ := properties hr
  have h3 : 3 ≤ r := by
    have h₂ := hp.two_le
    have hn := hp.coprime_iff_not_dvd.mp hco
    by_contra! h
    exact hn ((show r = 2 by omega).symm ▸ he)
  have hk : Covers (m*modulus r) (2*l*r) := by
    intro d hd
    obtain ⟨ha,hb⟩ := Nat.coprime_mul_iff_right.mp hd
    exact Nat.coprime_mul_iff_right.mpr ⟨hs d ha,hb.pow_right _⟩
  refine le_trans (estimate (Nat.mul_pos hm (modulus_pos hp)) hk hz hu
    (Real.log_pos (by exact_mod_cast hx)) (mass_twelve hp h3 hl z) (C:=96) (by norm_num) c) ?_
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

end PrimeLaw.Sift
