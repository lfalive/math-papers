import RsFactor
import RsPeriod

/-! Off-diagonal terms have zero mean over a full period, since
some prime occurs just once. Only an incomplete period costs. -/
open Finset
namespace RankSieve

def both (E : Bans) (S T : Finset ℕ) (p x : ℕ) :=
  (if p∈S then centered E p x else 1) * (if p∈T then centered E p x else 1)

def weight (E : Bans) (S : Finset ℕ) := ∏ p∈S, odds E p

variable {P S T : Finset ℕ} {E : Bans}

theorem weight_nonneg (h : Legal P E) (hs : S ⊆ P) :
    0 ≤ weight E S := prod_nonneg fun _ hp => (factor_bounds h (hs hp)).1

theorem pair_eq (E : Bans) (S T : Finset ℕ) (y : ℕ) :
    test (both E S T) (S ∪ T) y = test (centered E) S y * test (centered E) T y := by
  unfold test both
  rw [prod_mul_distrib,prod_ite_mem _ S (fun p => centered E p (y%p)),
    prod_ite_mem _ T (fun p => centered E p (y%p)),
    inter_eq_right.mpr subset_union_left,inter_eq_right.mpr subset_union_right]

theorem both_bound (h : Legal P E) (hs : S ⊆ P) (ht : T ⊆ P)
    (p : ℕ) (_ : p∈S ∪ T) (x : ℕ) :
    |both E S T p x| ≤ 1 := by
  unfold both
  rw [abs_mul]
  have one (U : Finset ℕ) (hu : U ⊆ P) :
      |if p∈U then centered E p x else 1| ≤ 1 := by
    split
    · exact centered_bound h (hu ‹_›) x
    simp
  exact (mul_le_mul (one _ hs) (one _ ht) (abs_nonneg _) zero_le_one).trans (by simp)

theorem pair_mean (h : Legal P E) (hs : S ⊆ P) (ht : T ⊆ P) :
    (∑ y∈range (modulus (S ∪ T)), test (both E S T) (S ∪ T) y) =
      modulus (S ∪ T) * (if S=T then weight E S else 0) := by
  rw [complete (fun i hi => (h i (union_subset hs ht hi)).1)]
  by_cases he : S=T
  · subst T
    rw [union_idempotent,ite_eq_left rfl,modulus,weight,Nat.cast_prod,←prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    simp only [both,hp,ite_true]
    exact centered_square h (hs hp)
  rw [ite_eq_right he,mul_zero]
  have hp : ∃ p, ¬ (p∈S ↔ p∈T) := by
    by_contra! hn
    exact he (Finset.ext hn)
  obtain ⟨p,hp⟩ := hp
  by_cases ps : p∈S
  · have pt : p∉T := fun hh => hp (iff_of_true ps hh)
    apply prod_eq_zero (mem_union.mpr (Or.inl ps))
    simp only [both,ps,pt,ite_true,ite_false,mul_one]
    exact centered_zero h (hs ps)
  have pt : p∈T := by by_contra hn;exact hp (iff_of_false ps hn)
  apply prod_eq_zero (mem_union.mpr (Or.inr pt))
  simp only [both,ps,pt,ite_true,ite_false,one_mul]
  exact centered_zero h (ht pt)

theorem pair_bound (h : Legal P E) (hs : S ⊆ P) (ht : T ⊆ P) (Y a : ℕ) :
    (∑ y∈range Y, test (centered E) S (a+y)*test (centered E) T (a+y)) ≤
    Y*(if S=T then weight E S else 0)+modulus (S ∪ T) := by
  have hp := modulus_pos (S:=S ∪ T) (fun p hi => (h p (union_subset hs ht hi)).1)
  simp_rw [←pair_eq]
  apply remainder hp _ _ _ (test_mod _ _) (fun y =>
    (le_abs_self _).trans (bounded (both_bound h hs ht) y)) (pair_mean h hs ht)
  split
  · exact weight_nonneg h hs
  exact le_rfl

end RankSieve

#print axioms RankSieve.weight_nonneg
#print axioms RankSieve.pair_eq
#print axioms RankSieve.both_bound
#print axioms RankSieve.pair_mean
#print axioms RankSieve.pair_bound
