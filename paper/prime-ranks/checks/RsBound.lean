import RsPair

open Finset
namespace RankSieve

abbrev Family := Finset (Finset ℕ)

def mass (E : Bans) (D : Family) := ∑ S ∈ D, weight E S

def cost (D : Family) : ℚ := ∑ S∈D, ∑ T∈D, (modulus (S ∪ T):ℚ)

def witness (E : Bans) (D : Family) (n : ℕ) := ∑ S∈D, test (centered E) S n

variable {P : Finset ℕ} {D : Family} {E : Bans}

theorem expand_square (E : Bans) (D : Family) (Y a : ℕ) :
    (∑ y∈range Y, witness E D (a+y)^2) =
      ∑ S∈D, ∑ T∈D, ∑ y∈range Y,
        test (centered E) S (a+y)*test (centered E) T (a+y) := by
  simp_rw [witness,sq,sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem upper_square (h : Legal P E) (hd : ∀ S∈D, S ⊆ P) (Y a : ℕ) :
    (∑ y∈range Y, witness E D (a+y)^2) ≤ Y*mass E D+cost D := by
  rw [expand_square]
  have hm := sum_le_sum (s:=D) fun S hs =>
    sum_le_sum (s:=D) fun T ht => pair_bound h (hd S hs) (hd T ht) Y a
  apply hm.trans
  simp_rw [sum_add_distrib,←mul_sum]
  unfold cost mass
  rw [sum_congr (s₂:=D) (f:=fun S => ∑ T∈D, if S=T then weight E S else 0)
    (g:=fun S => weight E S) rfl (by intro S hs; simp [hs])]

theorem witness_large (hd : ∀ S∈D, S ⊆ P) {n : ℕ} (hn : ∀ p∈P, n%p ∉ E p) :
    witness E D n = mass E D := by
  apply sum_congr rfl
  intro S hs
  apply prod_congr rfl
  intro p hp
  exact ite_eq_right (hn p (hd S hs hp))

theorem sieve_count (h : Legal P E) (hd : ∀ S∈D, S ⊆ P) (Y a : ℕ)
    {A : Finset ℕ} (hi : A ⊆ range Y) (ha : ∀ y∈A, ∀ p∈P, (a+y)%p ∉ E p) :
    A.card*(mass E D)^2 ≤ Y*mass E D+cost D := by
  apply le_trans _ (upper_square h hd Y a)
  calc
    _ = ∑ y ∈ A, witness E D (a+y)^2 := by
      rw [←nsmul_eq_mul,←sum_const]
      exact sum_congr rfl fun y hy => congrArg (·^2) (witness_large hd (ha y hy)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => sq_nonneg _)

end RankSieve

#print axioms RankSieve.expand_square
#print axioms RankSieve.upper_square
#print axioms RankSieve.witness_large
#print axioms RankSieve.sieve_count
