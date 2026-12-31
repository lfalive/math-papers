import RsBound

open Finset
namespace RankSieve

def level (P : Finset ℕ) (L : ℕ) := P.powerset.filter fun S => modulus S ≤ L

variable {P S T : Finset ℕ} {L : ℕ} {E : Bans}

theorem in_level (h : S ∈ level P L) : S ⊆ P ∧ modulus S ≤ L :=
  ⟨mem_powerset.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩

theorem level_size (hp : ∀ p∈P, Nat.Prime p) : (level P L).card ≤ L := by
  have sub {S T : Finset ℕ} (hs : S ⊆ P) (ht : T ⊆ P) (he : modulus S=modulus T) : S ⊆ T := by
    intro p hm
    have hh := hp p (hs hm)
    by_contra hn
    have hc := cop_mod hh (fun i hi => hp i (ht hi)) hn
    exact hh.coprime_iff_not_dvd.mp hc (he ▸ (show p∣modulus S from dvd_prod_of_mem _ hm))
  apply le_trans (b:=(range L).card) _ (card_range L).le
  have hh {S : Finset ℕ} (h : S∈level P L) : 0 < modulus S :=
    modulus_pos fun p h' => hp p ((in_level h).1 h')
  apply card_le_card_of_injOn (fun S => modulus S - 1)
  · intro S hs
    have := hh hs
    have := (in_level hs).2
    apply mem_range.mpr
    dsimp
    omega
  intro S hs T ht he
  have := hh hs
  have := hh ht
  dsimp at he
  have e : modulus S = modulus T := by omega
  exact Subset.antisymm (sub (in_level hs).1 (in_level ht).1 e)
    (sub (in_level ht).1 (in_level hs).1 e.symm)

theorem level_pair (hp : ∀ p∈P, Nat.Prime p)
    (hs : S ∈ level P L) (ht : T ∈ level P L) : modulus (S ∪ T) ≤ L*L := by
  have hu : 0<modulus (S ∩ T) :=
    modulus_pos fun p h => hp p ((in_level hs).1 (mem_inter.mp h).1)
  calc
    _ ≤ modulus (S ∪ T)*modulus (S ∩ T) := Nat.le_mul_of_pos_right _ hu
    _ = modulus S * modulus T := prod_union_inter
    _ ≤ _ := Nat.mul_le_mul (in_level hs).2 (in_level ht).2

theorem cost_four (hp : ∀ p∈P, Nat.Prime p) (L : ℕ) :
    cost (level P L) ≤ (L:ℚ)^4 := by
  have h : ((level P L).card:ℚ) ≤ L := Nat.cast_le.mpr (level_size hp)
  calc
    _ ≤ ∑ _ ∈ level P L, ∑ _ ∈ level P L, ((L*L:ℕ):ℚ) :=
      sum_le_sum fun _ hs => sum_le_sum fun _ ht => Nat.cast_le.mpr (level_pair hp hs ht)
    _ = ((level P L).card:ℚ)^2 * (L:ℚ)^2 := by
      simp only [sum_const,nsmul_eq_mul,Nat.cast_mul]; ring
    _ ≤ (L:ℚ)^2 * (L:ℚ)^2 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) h _) (sq_nonneg _)
    _ = _ := by ring

theorem level_bound (h : Legal P E) (Y a L : ℕ) {A : Finset ℕ} (hi : A ⊆ range Y)
    (ha : ∀ y∈A, ∀ p∈P, (a+y)%p ∉ E p) :
    A.card*(mass E (level P L))^2 ≤ Y*mass E (level P L)+(L:ℚ)^4 := by
  apply (sieve_count h (fun _ hs => (in_level hs).1) Y a hi ha).trans
  exact add_le_add_right (cost_four (fun p hp => (h p hp).1) L) _

end RankSieve

#print axioms RankSieve.in_level
#print axioms RankSieve.level_size
#print axioms RankSieve.level_pair
#print axioms RankSieve.cost_four
#print axioms RankSieve.level_bound
