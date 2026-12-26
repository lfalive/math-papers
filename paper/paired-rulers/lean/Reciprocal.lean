import Grid
open Finset Polynomial
noncomputable section
namespace JointGrid
variable {I : Type*}

lemma center_pos (p : ℝ[X]) (hp : p.coeff 0 ≠ 0) :
    0 < (p * p.reverse).coeff p.natDegree := by
  rw [coeff_mul]
  have eq (t : ℕ × ℕ) (ht : t ∈ antidiagonal p.natDegree) :
      p.reverse.coeff t.2 = p.coeff t.1 := by
    have hh := mem_antidiagonal.mp ht
    rw [coeff_reverse,revAt_le (by omega),show p.natDegree - t.2 = t.1 by omega]
  refine sum_pos' (fun t ht => ?_) ⟨(0,p.natDegree),by simp,?_⟩
  · rw [eq t ht]
    exact mul_self_nonneg _
  rw [eq (0,p.natDegree) (by simp)]
  exact mul_self_pos.mpr hp

lemma reverse_factor (m : ℝ) (hm : m ≠ 0) :
    X - C m⁻¹ = C (-m⁻¹) * (X - C m).reverse := by
  rw [Polynomial.reverse,natDegree_X_sub_C,reflect_sub,reflect_one_X,reflect_C,pow_one,
    map_neg,mul_sub,mul_one,← mul_assoc,neg_mul,← map_mul,inv_mul_cancel₀ hm,map_one]
  ring

lemma reverse_direction (s : Finset I) (m : I → ℝ) (hm : ∀ i ∈ s, m i ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ direction s (fun i => (m i)⁻¹) = C c * (direction s m).reverse := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp [direction,Polynomial.reverse,reflect_one]⟩
  | @insert i s hi ih =>
    have hn := hm i (mem_insert_self _ _)
    obtain ⟨c,hc,he⟩ := ih (fun j hj => hm j (mem_insert_of_mem hj))
    refine ⟨-(m i)⁻¹*c,mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hn)) hc,?_⟩
    unfold direction at *
    rw [prod_insert hi,prod_insert hi,he,reverse_mul_of_domain,reverse_factor _ hn,map_mul]
    ring

theorem reciprocal_center (s : Finset I) (m : I → ℝ) (hm : ∀ i ∈ s, m i ≠ 0) :
    (direction (s.disjSum s) (Sum.elim m (fun i => (m i)⁻¹))).coeff s.card ≠ 0 := by
  rw [direction,prod_disjSum]
  change (direction s m * direction s (fun i => (m i)⁻¹)).coeff s.card ≠ 0
  obtain ⟨c,hc,hf⟩ := reverse_direction s m hm
  obtain ⟨_,h0,_,hd,_⟩ := properties s m hm
  rw [hf,mul_left_comm,coeff_C_mul]
  have hp := center_pos _ h0
  rw [hd] at hp
  exact mul_ne_zero hc hp.ne'

theorem avoid_reciprocal (s : Finset I) (m p q : I → ℝ) (hm : ∀ i ∈ s, m i ≠ 0)
    {A B : Finset ℝ} (ha : s.card < A.card) (hb : s.card < B.card) :
    ∃ x ∈ A, ∃ y ∈ B, ∀ i ∈ s, x ≠ m i*y+p i ∧ x ≠ (m i)⁻¹*y+q i := by
  let M := Sum.elim m (fun i => (m i)⁻¹)
  have hM (t) (ht : t ∈ s.disjSum s) : M t ≠ 0 := by
    cases t with
    | inl i => exact hm i (by simpa using ht)
    | inr i => exact inv_ne_zero (hm i (by simpa using ht))
  obtain ⟨x,hx,y,hy,he⟩ := avoid_of_coeff A B _ M (Sum.elim p q) hM
    ⟨s.card,s.card,by rw [card_disjSum],ha,hb,reciprocal_center _ _ hm⟩
  exact ⟨x,hx,y,hy,fun i hi => ⟨he (.inl i) (by simpa),he (.inr i) (by simpa)⟩⟩

#print axioms reciprocal_center
#print axioms avoid_reciprocal
end JointGrid
