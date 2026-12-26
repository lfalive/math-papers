import Variations
namespace JointGrid
open Polynomial Finset
variable {I : Type*}

noncomputable def direction (s : Finset I) (m : I → ℝ) : ℝ[X] :=
  ∏ i ∈ s, (X - C (m i))

noncomputable def reverseDir (s : Finset I) (m : I → ℝ) : ℝ[X] :=
  ∏ i ∈ s, -(X - C (-m i))

lemma Mirror.step {p q : ℝ[X]} (h : Mirror p q) (r : ℝ) :
    Mirror ((X-C r)*p) ((-(X-C (-r)))*q) := by
  intro i
  rw [neg_mul,coeff_neg]
  cases i with
  | zero =>
    simp only [mul_coeff_zero,coeff_sub,coeff_X_zero,coeff_C_zero,h 0]
    ring
  | succ i =>
    rw [coeff_X_sub_C_mul,coeff_X_sub_C_mul,h i,h (i+1),pow_succ]
    ring

lemma properties (s : Finset I) (m : I → ℝ) (hm : ∀ i ∈ s, m i ≠ 0) :
    let p := direction s m
    let q := reverseDir s m
    Mirror p q ∧ p.coeff 0 ≠ 0 ∧ q.coeff 0 ≠ 0 ∧ p.natDegree = s.card ∧
    p.roots.countP (0 < ·) + q.roots.countP (0 < ·) = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [direction,reverseDir,prod_empty]
    refine ⟨?_,by simp,by simp,by simp,by simp⟩
    intro i
    cases i <;> simp [coeff_one]
  | @insert i s hi ih =>
    have hmi := hm i (mem_insert_self _ _)
    obtain ⟨h,hp,hq,hn,hr⟩ := ih (fun j hj => hm j (mem_insert_of_mem hj))
    have hp' : direction s m ≠ 0 := by intro e; simp [e] at hp
    have hq' : reverseDir s m ≠ 0 := by intro e; simp [e] at hq
    have hx := X_sub_C_ne_zero (m i)
    have hy := X_sub_C_ne_zero (-m i)
    have hx' := mul_ne_zero hx hp'
    have hy' := mul_ne_zero (neg_ne_zero.mpr hy) hq'
    rw [show direction (insert i s) m = (X-C (m i))*direction s m from prod_insert hi,
        show reverseDir (insert i s) m = (-(X-C (-m i)))*reverseDir s m from prod_insert hi,
        card_insert_of_notMem hi]
    refine ⟨h.step _,?_,?_,?_,?_⟩
    · simp [mul_coeff_zero,hp,hmi]
    · simp [mul_coeff_zero,hq,hmi]
    · rw [natDegree_mul hx hp',hn,natDegree_X_sub_C]
      omega
    · rw [roots_mul hx',roots_mul hy',roots_neg,roots_X_sub_C,roots_X_sub_C]
      rcases lt_or_gt_of_ne hmi with hneg|hpos
      · simp [hneg,not_lt.mpr hneg.le]
        omega
      · simp [hpos,not_lt.mpr hpos.le]
        omega

theorem no_gap (s : Finset I) (m : I → ℝ) (hm : ∀ i ∈ s, m i ≠ 0) (k : ℕ)
    (hk : k < s.card) :
    (direction s m).coeff k ≠ 0 ∨ (direction s m).coeff (k+1) ≠ 0 := by
  obtain ⟨h,hp,_,hn,hr⟩ := properties s m hm
  have hv := (direction s m).roots_countP_pos_le_signVariations
  have hw := (reverseDir s m).roots_countP_pos_le_signVariations
  exact (variation_bound _ _ h hp).2 (by omega) k (by omega)

theorem fits (s : Finset I) (m : I → ℝ) (hm : ∀ i ∈ s, m i ≠ 0) (a b : ℕ)
    (ha : 0<a) (hb : 0<b) (hc : s.card+3 ≤ a+b) :
    ∃ x y : ℕ, x+y=s.card ∧ x<a ∧ y<b ∧ (direction s m).coeff x ≠ 0 := by
  obtain ⟨_,h0,_,hd,_⟩ := properties s m hm
  by_cases h : s.card < b
  · exact ⟨0,s.card,by omega,ha,h,h0⟩
  by_cases h' : s.card < a
  · refine ⟨s.card,0,by omega,h',hb,?_⟩
    rw [←hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro e; simp [e] at h0)
  let k := s.card+1-b
  have hk : k < s.card := by dsimp [k];omega
  rcases no_gap s m hm k hk with h|h
  · exact ⟨k,s.card-k,by omega,by dsimp [k];omega,by dsimp [k];omega,h⟩
  · exact ⟨k+1,s.card-(k+1),by omega,by dsimp [k];omega,by dsimp [k];omega,h⟩

#print axioms no_gap
#print axioms fits
end JointGrid
