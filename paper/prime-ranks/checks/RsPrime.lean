import RsLevel
import Mathlib.Order.Interval.Finset.Nat

open Finset
namespace RankSieve

def residues (T : Finset ℕ) : Bans := fun p => T.image (· % p)

def exceptions (T P : Finset ℕ) := (T ×ˢ P).image (fun x => x.1+x.2)

variable {T P N : Finset ℕ} {a Y : ℕ}

theorem residue_rule (hp : ∀ p∈P, Nat.Prime p ∧ 2*T.card < p) :
    Legal P (residues T) := by
  intro p hi
  refine ⟨(hp p hi).1,?_,lt_of_le_of_lt (Nat.mul_le_mul_left _ card_image_le) (hp p hi).2⟩
  intro i hh
  obtain ⟨x,_,rfl⟩ := mem_image.mp hh
  exact mem_range.mpr (Nat.mod_lt _ (hp p hi).1.pos)

theorem rare {n : ℕ} (hn : ∀ x∈T, Nat.Prime (n-x)) (he : n∉exceptions T P)
    (hp : ∀ p∈P, Nat.Prime p) : ∀ p∈P, n%p ∉ residues T p := by
  intro p hi hh
  obtain ⟨x,hx,eq⟩ := mem_image.mp hh
  have hu := (hn x hx).pos
  have hs : x≤n := by omega
  have hd := (Nat.modEq_iff_dvd' hs).mp (show x ≡ n [MOD p] from eq)
  have hv := ((Nat.dvd_prime (hn x hx)).mp hd).resolve_left (hp p hi).ne_one
  exact he (mem_image.mpr ⟨(x,p),mem_product.mpr ⟨hx,hi⟩,show x+p=n by omega⟩)

theorem sifted {E : Bans} (h : Legal P E) (L : ℕ) (hi : N ⊆ Ico a (a+Y))
    (ha : ∀ n∈N, ∀ p∈P, n%p ∉ E p) :
    N.card*(mass E (level P L))^2 ≤ Y*mass E (level P L)+(L:ℚ)^4 := by
  let B := N.image (· - a)
  have hb : B.card=N.card := by
    apply card_image_of_injOn
    intro x hx y hy he
    have := (mem_Ico.mp (hi hx)).1
    have := (mem_Ico.mp (hi hy)).1
    dsimp at he
    omega
  rw [←hb]
  apply level_bound h
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have := mem_Ico.mp (hi hx)
    apply mem_range.mpr
    omega
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  rw [Nat.add_sub_of_le (mem_Ico.mp (hi hx)).1]
  exact ha x hx

theorem prime_count (hp : ∀ p∈P, Nat.Prime p ∧ 2*T.card < p) (L : ℕ)
    (hi : N ⊆ Ico a (a+Y)) (hn : ∀ n∈N, ∀ x∈T, Nat.Prime (n-x)) :
    let G := mass (residues T) (level P L)
    N.card * G^2 ≤ Y*G+(L:ℚ)^4+((T.card:ℚ)*P.card)*G^2 := by
  let B := N \ exceptions T P
  have hb : N.card ≤ B.card+T.card*P.card := by
    have hs : N ⊆ B ∪ exceptions T P := by
      intro x hx
      by_cases h : x∈exceptions T P
      · exact mem_union.mpr (Or.inr h)
      exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hx,h⟩))
    apply (card_le_card hs).trans
    apply (card_union_le _ _).trans
    exact Nat.add_le_add_left (card_image_le.trans_eq (card_product T P)) _
  have hm : B ⊆ Ico a (a+Y) := Subset.trans sdiff_subset hi
  have hh := sifted (residue_rule hp) L hm (fun n hh =>
    rare (hn n (mem_sdiff.mp hh).1) (mem_sdiff.mp hh).2 (fun p h => (hp p h).1))
  intro G
  have h' : (N.card:ℚ) ≤ B.card+(T.card:ℚ)*P.card := by exact_mod_cast hb
  apply (mul_le_mul_of_nonneg_right h' (sq_nonneg G)).trans
  rw [add_mul]
  exact add_le_add_left hh _

end RankSieve

#print axioms RankSieve.residue_rule
#print axioms RankSieve.rare
#print axioms RankSieve.sifted
#print axioms RankSieve.prime_count
