import RsMass
import RsPrime

/-! An additive certificate bounds the missing tail of the Euler product.
One can use rational enclosures of logarithms or integer bit lengths. -/
open Finset
namespace RankSieve

variable {P T N : Finset ℕ} {E : Bans} {L a Y : ℕ} {b : ℚ} {c : ℕ → ℚ}

def Budget (P : Finset ℕ) (E : Bans) (L : ℕ) (b : ℚ) (c : ℕ → ℚ) :=
  0 < b ∧ (∀ p∈P, 0≤c p) ∧
  (∀ S ⊆ P, L < modulus S → b ≤ ∑ p∈S, c p) ∧
  2*(∑ p∈P, c p*((E p).card:ℚ)/p) ≤ b

theorem half (h : Legal P E) (hb : Budget P E L b c) :
    full E P ≤ 2*mass E (level P L) := by
  obtain ⟨h1,h2,h3,h4⟩ := hb
  have hn := (mass_pos h).le
  have hh : b*full E P ≤ b*mass E (level P L) +
      (∑ p∈P, c p*((E p).card:ℚ)/p)*full E P := by
    rw [← first_moment h,←mass_all,mass,mass,level,sum_filter,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro S hs
    have hu := mem_powerset.mp hs
    have hw := weight_nonneg h hu
    split
    · exact le_add_of_nonneg_right
        (mul_nonneg (sum_nonneg fun p hp => h2 p (hu hp)) hw)
    rename_i ht
    rw [mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_right (h3 S hu (lt_of_not_ge ht)) hw
  apply le_of_mul_le_mul_left _ h1
  linarith [mul_le_mul_of_nonneg_right h4 hn]

theorem prime_product (hp : ∀ p∈P, Nat.Prime p ∧ 2*T.card < p)
    (hi : N ⊆ Ico a (a+Y)) (hn : ∀ n∈N, ∀ x∈T, Nat.Prime (n-x))
    (hb : Budget P (residues T) L b c) :
    let F := full (residues T) P
    (N.card:ℚ) ≤ 2*Y/F + 4*(L:ℚ)^4/F^2 + T.card*(P.card:ℚ) := by
  intro F
  let G := mass (residues T) (level P L)
  have hf : 0 < F := mass_pos (residue_rule hp)
  have hg : F ≤ 2*G := half (residue_rule hp) hb
  have hgp : 0 < G := by linarith
  have hh : (N.card:ℚ) ≤ Y/G+(L:ℚ)^4/G^2+T.card*(P.card:ℚ) := by
    have hs : N.card*G^2 ≤ Y*G+(L:ℚ)^4+((T.card:ℚ)*P.card)*G^2 :=
      prime_count hp L hi hn
    apply le_of_mul_le_mul_right _ (pow_pos hgp 2)
    apply hs.trans_eq
    field_simp
  apply hh.trans
  apply add_le_add_left
  apply add_le_add
  · rw [div_le_div_iff₀ hgp hf]
    linarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg Y)]
  rw [div_le_div_iff₀ (pow_pos hgp _) (pow_pos hf _)]
  have ht := pow_le_pow_left₀ hf.le hg 2
  linarith [mul_le_mul_of_nonneg_left ht (pow_nonneg (Nat.cast_nonneg (α:=ℚ) L) 4)]

end RankSieve

#print axioms RankSieve.half
#print axioms RankSieve.prime_product
