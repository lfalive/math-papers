import Mathlib
namespace StackPencil
open Finset Module
open scoped Classical RealInnerProductSpace
noncomputable section
variable {F : Type*} [Field F] [Algebra F ℝ]
set_option maxHeartbeats 1800000

def Enough (F : Type*) [Field F] [Algebra F ℝ] (t : ℝ) (n : ℕ) :=
  LinearIndependent F fun i : Fin n => t^(i:ℕ)

lemma Enough.mono {t : ℝ} {n m : ℕ} (h : Enough F t n) (hm : m ≤ n) :
    Enough F t m := by
  exact LinearIndependent.comp h (Fin.castLE hm) (Fin.castLE_injective hm)

open Polynomial in
lemma of_transcendental {t : ℝ} (ht : Transcendental F t) (n : ℕ) : Enough F t n := by
  unfold Enough
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  simp_rw [Algebra.smul_def, ← aeval_monomial, ← map_sum] at hg
  have h0 : ∑ j : Fin n, monomial (j:ℕ) (g j) = 0 := by
    by_contra hn
    exact ht ⟨_,hn,hg⟩
  apply_fun lcoeff F i at h0
  simp_rw [map_sum,lcoeff_apply,coeff_monomial,Finsupp.single_apply,Fin.val_eq_val,
    Finset.sum_ite_eq'] at h0
  exact (ite_eq_left <| Finset.mem_univ _).symm.trans h0

lemma of_degree {t : ℝ} {n : ℕ} (ht : n ≤ (minpoly F t).natDegree) :
    Enough F t n :=
  Enough.mono (linearIndependent_pow (K:=F) t) ht

/-- If a nonzero finite-dimensional space is contained in a scalar
multiple of itself, the scalar has bounded algebraic degree. -/
lemma escape {X : Submodule F ℝ} [FiniteDimensional F X] {t d : ℝ}
    (hd : d ∈ X) (hne : d ≠ 0) {n : ℕ} (hi : Enough F t n) (hn : finrank F X < n) :
    ¬ X ≤ X.map (LinearMap.mulLeft F t) := by
  intro he
  have eq := Submodule.eq_of_le_of_finrank_le he (Submodule.finrank_map_le _ _)
  have closed (x : ℝ) (hx : x ∈ X) : t*x ∈ X :=
    (show X.map (LinearMap.mulLeft F t) ≤ X from eq.symm.le) (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)
  have hpow (m : ℕ) : d*t^m ∈ X := by
    induction m with
    | zero => simpa using hd
    | succ m ih =>
      rw [pow_succ',←mul_assoc,mul_comm d,mul_assoc]
      exact closed _ ih
  let v : Fin n → X := fun i => ⟨d*t^(i:ℕ),hpow _⟩
  have hv : LinearIndependent F v := by
    apply LinearIndependent.of_comp X.subtype
    exact LinearIndependent.map' hi (LinearMap.mulLeft F d)
      (LinearMap.ker_eq_bot.mpr (fun x y e => mul_left_cancel₀ hne e))
  have hf := hv.fintype_card_le_finrank
  rw [Fintype.card_fin] at hf
  exact not_lt_of_ge hf hn

def space (F : Type*) [Field F] [Algebra F ℝ] (A : Finset ℝ) (o : ℝ) :=
  Submodule.span F (↑((A.erase o).image fun x : ℝ => x-o) : Set ℝ)

instance (A : Finset ℝ) (o : ℝ) : FiniteDimensional F (space F A o) := by
  unfold space;infer_instance

lemma space_rank (F : Type*) [Field F] [Algebra F ℝ] (A : Finset ℝ) {o : ℝ} (ho : o ∈ A) :
    finrank F (space F A o) < A.card := by
  have h1 : ((A.erase o).image fun x : ℝ => x-o).card ≤ (A.erase o).card := card_image_le
  have h2 := card_lt_card (erase_ssubset ho)
  exact lt_of_le_of_lt (finrank_span_finset_le_card _) (h1.trans_lt h2)

lemma mem_space (F : Type*) [Field F] [Algebra F ℝ] {A : Finset ℝ} {x : ℝ} (hx : x ∈ A)
    (o : ℝ) : x-o ∈ space F A o := by
  by_cases he : x=o
  · rw [he,sub_self];exact zero_mem _
  exact Submodule.subset_span (mem_image.mpr ⟨x,mem_erase.mpr ⟨he,hx⟩,rfl⟩)

#print axioms of_transcendental
#print axioms of_degree
#print axioms escape
#print axioms space_rank
end
end StackPencil
