import SparseDivisors
import Mathlib.Data.Nat.Factorization.Basic

namespace SparseTransfer
open Finset
abbrev Triple := ℕ × ℕ × ℕ
def box (H : ℕ) := Icc 1 H ×ˢ Icc 1 H ×ˢ Icc 1 H
def vol (r : Triple) := r.1*r.2.1*r.2.2
def pack (a b : ℕ) : Triple := (a.gcd b,a/(a.gcd b),b/(a.gcd b))
def unpack (r : Triple) := (r.1*r.2.1,r.1*r.2.2)

lemma unpack_id (a b : ℕ) : unpack (pack a b) = (a,b) := by
  exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b))
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b))

lemma volume (a b : ℕ) (ha : 0 < a) : vol (pack a b) = a.lcm b := by
  let g := a.gcd b
  have h₁ : g*(a/g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have h₂ : g*(b/g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  apply Nat.eq_of_mul_eq_mul_left (show 0 < g from Nat.gcd_pos_of_pos_left b ha)
  change g*(g*(a/g)*(b/g)) = a.gcd b*a.lcm b
  rw [Nat.gcd_mul_lcm,h₁,← mul_assoc,mul_comm g a,mul_assoc,h₂]

lemma pair_count {n H : ℕ} (hn : n ∈ Icc 1 H) :
    n.divisors.card^2 ≤ ((box H).filter fun r => vol r ∣ n).card := by
  rw [sq,←card_product]
  apply card_le_card_of_injOn (fun p => pack p.1 p.2)
  · rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    have hap := Nat.pos_of_mem_divisors ha
    have hbp := Nat.pos_of_mem_divisors hb
    have ha' := Nat.dvd_of_mem_divisors ha
    have hb' := Nat.dvd_of_mem_divisors hb
    have hp' : 0<n := (mem_Icc.mp hn).1
    have h₁ := (Nat.le_of_dvd hp' ha').trans (mem_Icc.mp hn).2
    have h₂ := (Nat.le_of_dvd hp' hb').trans (mem_Icc.mp hn).2
    have hg := Nat.gcd_pos_of_pos_left b hap
    have h₃ := Nat.le_of_dvd hap (Nat.gcd_dvd_left a b)
    have h₄ := Nat.le_of_dvd hbp (Nat.gcd_dvd_right a b)
    refine mem_filter.mpr ⟨?_,(volume a b hap).symm ▸ Nat.lcm_dvd ha' hb'⟩
    simp only [pack,box,mem_product,mem_Icc]
    exact ⟨⟨hg,h₃.trans h₁⟩,⟨Nat.div_pos h₃ hg,(Nat.div_le_self _ _).trans h₁⟩,
      ⟨Nat.div_pos h₄ hg,(Nat.div_le_self _ _).trans h₂⟩⟩
  rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
  exact (unpack_id a b).symm.trans ((congrArg unpack h).trans (unpack_id c d))

lemma mult_count (H v : ℕ) :
    ((Icc 1 H).filter fun n => v ∣ n).card = H/v := by
  rw [← Nat.card_multiples']
  congr 1
  ext i
  simp only [mem_filter,mem_Icc,mem_range]
  omega

#print axioms pair_count
#print axioms mult_count
end SparseTransfer
