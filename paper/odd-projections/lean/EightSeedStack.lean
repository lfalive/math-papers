import StackRatio
namespace OddProjectionResearch
open Finset
noncomputable section

/-- Only rows in one adapted coordinate system need to be sparse.
No distinctness assumption on the other displacements. -/
theorem stack_of_sparse_rows (P : Finset Plane) (K : Finset ℝ)
    (hp : P.Nonempty) (hk : 2 ≤ K.card) (A B C D : ℝ)
    (ha : ∃ a, HGap (baseChange P A B C D) a)
    (hrows : ∀ t : ℝ, ((baseChange P A B C D).filter fun p => p.2 = t).card ≤ 2) :
    StackOdd P K := by
  classical
  obtain ⟨a,ha,hmax⟩ := largest_odd_displacement _ ha
  obtain ⟨b,hb,hmin⟩ := least_odd_gap K hk
  obtain ⟨ha',hb',_⟩ := extremal_matches _ _ _ _ ha hb hmax hmin
  by_contra h
  obtain ⟨s,t,hc⟩ := stack_forces_pattern P K hp h A B C D a b ha hb hmax hmin
  let T := K.filter fun k => (s-a/b*k,t) ∈ baseChange P A B C D
  let f (k : ℝ) : Plane := (s-a/b*k,t)
  have hf : Function.Injective f := by
    intro k l he
    have he' : s-a/b*k = s-a/b*l := congrArg Prod.fst he
    exact mul_left_cancel₀ (div_pos ha' hb').ne' (by linarith)
  have hs : T.image f ⊆ (baseChange P A B C D).filter fun p => p.2 = t := by
    intro p h'
    obtain ⟨k,hk',rfl⟩ := mem_image.mp h'
    exact mem_filter.mpr ⟨(mem_filter.mp hk').2,rfl⟩
  have hh := (card_le_card hs).trans (hrows t)
  rw [card_image_of_injective _ hf] at hh
  exact (not_lt_of_ge hh) hc

/-- Equation (1) of Kalmanovich and Nivasch, arXiv:2612.11566.
Kept local to avoid pulling in the separate homothetic-lift dependency chain. -/
def planarEight : Finset Plane :=
  {(0,-1),(3,-1),(-4,0),(0,0),(6,0),(-1,1),(2,1),(0,2)}

/-- Coordinates (x-5y,x+y) of the eight-point seed in equation (1)
of Kalmanovich and Nivasch, arXiv:2612.11566. -/
private theorem eight_coord :
    baseChange planarEight 1 (-5) 1 1 =
    {(5,-1),(8,2),(-4,-4),(0,0),(6,6),(-6,0),(-3,3),(-10,2)} := by
  simp only [baseChange,planarEight,image_insert,image_singleton]
  norm_num

/-- All translates of the published planar all-even seed at any set of
two or more heights. The heights may include zero. -/
theorem published_eight_all_stacks (K : Finset ℝ) (hk : 2 ≤ K.card) :
    StackOdd planarEight K := by
  classical
  apply stack_of_sparse_rows _ _ (by simp [planarEight]) hk 1 (-5) 1 1
  · rw [eight_coord]
    have h := frame_gap ({(5,-1),(8,2),(-4,-4),(0,0),(6,6),(-6,0),(-3,3),(-10,2)} :
      Finset Plane) (-10) 8 2 (by norm_num) (by simp) (by simp)
      (by intro p hp; simp only [mem_insert,mem_singleton] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num)
      (by intro p hp; simp only [mem_insert,mem_singleton] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num)
      (by intro p hp; simp only [mem_insert,mem_singleton] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num)
    exact ⟨_,h.1⟩
  · rw [eight_coord]
    intro t
    let X := fun t : ℝ =>
      if t = 0 then (0 : ℝ) else if t = 2 then 8 else
      if t = -1 then 5 else if t = 6 then 6 else if t = 3 then -3 else -4
    let Y := fun t : ℝ => if t = 0 then (-6 : ℝ) else -10
    apply le_trans (b:=({(X t,t),(Y t,t)} : Finset Plane).card) _ card_le_two
    apply card_le_card
    intro p hp
    simp only [mem_filter,mem_insert,mem_singleton] at hp
    obtain ⟨hm,he⟩ := hp
    subst t
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [X,Y]

#print axioms stack_of_sparse_rows
#print axioms published_eight_all_stacks
end
end OddProjectionResearch
