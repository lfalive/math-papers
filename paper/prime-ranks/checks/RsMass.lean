import RsLevel

open Finset
namespace RankSieve

def full (E : Bans) (P : Finset ℕ) := ∏ p∈P, (1+odds E p)

variable {P : Finset ℕ} {E : Bans} {p : ℕ}

theorem mass_all (E : Bans) (P : Finset ℕ) : mass E P.powerset = full E P := by
  rw [full,prod_one_add]
  rfl

theorem mass_pos (h : Legal P E) : 0 < full E P :=
  prod_pos fun _ hp => add_pos_of_pos_of_nonneg zero_lt_one (factor_bounds h hp).1

theorem marginal (h : Legal P E) (hp : p ∈ P) :
    (∑ S∈P.powerset, if p∈S then weight E S else 0) =
    ((E p).card:ℚ)/p * full E P := by
  have he : P.powerset.filter (fun S => p∉S) = (P.erase p).powerset := by
    ext S
    simp only [mem_filter,mem_powerset]
    constructor
    · rintro ⟨hs,hn⟩ i hi
      exact mem_erase.mpr ⟨fun h => hn (h ▸ hi),hs hi⟩
    · exact fun hs => ⟨Subset.trans hs (erase_subset _ _), fun h => notMem_erase p P (hs h)⟩
  have hd : (p:ℚ)-(E p).card ≠ 0 := by
    have hsub : (E p).card < p := by have := (h p hp).2.2; omega
    exact (sub_pos.mpr (Nat.cast_lt.mpr hsub)).ne'
  have hp' : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (h p hp).1.ne_zero
  have e : full E P = (1+odds E p)*full E (P.erase p) := by
    unfold full
    exact (mul_prod_erase _ _ hp).symm
  rw [←sum_filter]
  have hh := sum_filter_add_sum_filter_not P.powerset (fun S => p∈S) (weight E)
  rw [he] at hh
  change _ + mass E (P.erase p).powerset = mass E P.powerset at hh
  rw [mass_all,mass_all,e] at hh
  rw [eq_sub_of_add_eq hh,e]
  unfold odds
  field_simp
  ring

theorem first_moment (h : Legal P E) (c : ℕ → ℚ) :
    (∑ S∈P.powerset, (∑ p∈S, c p) * weight E S) =
      (∑ p∈P, c p*((E p).card:ℚ)/p)*full E P := by
  have he (S : Finset ℕ) (hs : S∈P.powerset) :
      (∑ p∈S, c p)*weight E S =
      ∑ p∈P, c p*(if p∈S then weight E S else 0) := by
    simp_rw [mul_ite,mul_zero]
    rw [sum_ite_mem,inter_eq_right.mpr (mem_powerset.mp hs),sum_mul]
  rw [sum_congr rfl he,sum_comm,sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [←mul_sum,marginal h hp]
  ring

end RankSieve

#print axioms RankSieve.mass_all
#print axioms RankSieve.mass_pos
#print axioms RankSieve.marginal
#print axioms RankSieve.first_moment
