import DirectionalTriple
namespace OddProjectionResearch
open Finset
noncomputable section

/-- All-even stacks must reproduce the affine shape of an actual triple
of heights on a noncollapsed line, for every nonzero base coordinate. -/
theorem stack_forces_ratio (P : Finset Plane) (K : Finset ℝ) (hp : P.Nonempty)
    (hk : 2 ≤ K.card) (hno : ¬StackOdd P K)
    (A B : ℝ) (hne : A ≠ 0 ∨ B ≠ 0) :
    ∃ x ∈ P, ∃ y ∈ P, ∃ z ∈ P,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ area x y z = 0 ∧
      rowMap A B y ≠ rowMap A B x ∧
      ∃ i ∈ K, ∃ j ∈ K, ∃ k ∈ K, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (rowMap A B y - rowMap A B x)*(i-k) =
      (rowMap A B z - rowMap A B x)*(i-j) := by
  classical
  obtain ⟨p,hp',hlo⟩ := exists_min_image P (rowMap A B) hp
  obtain ⟨q,hq',hhi⟩ := exists_max_image P (rowMap A B) hp
  obtain ⟨b,hb,hmin⟩ := least_odd_gap K hk
  have hn : K.Nonempty := card_pos.mp (by omega)
  obtain ⟨h,x,hx,y,hy,z,hz,har,i,hi,j,hj,k,hk',hij,hik,hjk,he,hf,hb'⟩ :=
    forced_directional_triple P K hp hn hno A B _ _ b hne
      ⟨p,hp',rfl⟩ ⟨q,hq',rfl⟩ (fun w hw => ⟨hlo w hw,hhi w hw⟩) hb hmin
  have hr := (div_pos (sub_pos.mpr h) hb').ne'
  have hxy : rowMap A B y ≠ rowMap A B x :=
    sub_ne_zero.mp (he.symm ▸ mul_ne_zero hr (sub_ne_zero.mpr hij))
  have hxz : rowMap A B z ≠ rowMap A B x :=
    sub_ne_zero.mp (hf.symm ▸ mul_ne_zero hr (sub_ne_zero.mpr hik))
  have hyz : y ≠ z := by
    intro h'
    rw [h'] at he
    have e := mul_left_cancel₀ hr (he.symm.trans hf)
    exact hjk (by linarith only [e])
  refine ⟨x,hx,y,hy,z,hz,fun e => hxy (congrArg _ e.symm),
    fun e => hxz (congrArg _ e.symm),hyz,har,hxy,i,hi,j,hj,k,hk',hij,hik,hjk,?_⟩
  rw [he,hf]
  ring

/-- There is a choice of a single direction parallel to every collinear
triple in the base whose shape occurs among the heights. -/
def ParallelMatched (P : Finset Plane) (K : Finset ℝ) : Prop :=
  ∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
    ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z → area x y z = 0 →
    ∀ i ∈ K, ∀ j ∈ K, ∀ k ∈ K, i ≠ j → i ≠ k → j ≠ k →
    (rowMap A B y - rowMap A B x)*(i-k) =
    (rowMap A B z - rowMap A B x)*(i-j) →
    rowMap A B y = rowMap A B x

theorem stack_of_parallel_matched (P : Finset Plane) (K : Finset ℝ)
    (hp : P.Nonempty) (hk : 2 ≤ K.card) (hm : ParallelMatched P K) :
    StackOdd P K := by
  obtain ⟨A,B,hne,hm⟩ := hm
  by_contra h
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,ha,ht,i,hi,j,hj,k,hk',hij,hik,hjk,e⟩ :=
    stack_forces_ratio P K hp hk h A B hne
  exact ht (hm x hx y hy z hz hxy hxz hyz ha i hi j hj k hk' hij hik hjk e)

/-- There may be arbitrarily many lines with arbitrarily many base points
on each, provided all lines containing three or more are parallel. -/
theorem oddProjectionParallelTriples (P : Finset Plane) (K : Finset ℝ)
    (hp : P.Nonempty) (hk : 2 ≤ K.card)
    (A B : ℝ) (hne : A ≠ 0 ∨ B ≠ 0)
    (hpar : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P,
      x ≠ y → x ≠ z → y ≠ z → area x y z = 0 → rowMap A B y = rowMap A B x) :
    StackOdd P K := by
  apply stack_of_parallel_matched P K hp hk
  refine ⟨A,B,hne,?_⟩
  intro x hx y hy z hz hxy hxz hyz ha _ _ _ _ _ _ _ _ _ _
  exact hpar x hx y hy z hz hxy hxz hyz ha

#print axioms stack_forces_ratio
#print axioms stack_of_parallel_matched
#print axioms oddProjectionParallelTriples
end
end OddProjectionResearch
