import AnchorPart389
import Layout389
import Safe389

/-! The requests on movable components adjoining a particular vertex. -/
open Finset SimpleGraph
namespace WoW389.Anchor
noncomputable section
open Pri Pri.Arith WoW389.Tree
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (X : Finset V) (v : V)

def nonmate := cnt G v X + mark X v - 1
def levelK := min (nonmate G X v) 8
def takeN := min (cnt G v X) (9-mark X v)
omit [Fintype V] in
theorem can_take : ∃ Z ⊆ ends G X v, Z.card = takeN G X v :=
  exists_subset_card_eq (min_le_left _ _)

def places := (can_take G X v).choose
def own := if v ∈ X then ({part G X v} : Finset (Finset V)) else ∅
def rbit := if v ∈ X then rn G X v else 0
def observe (C : Finset V) := (places G X v).filter fun u => part G X u = C
def blocked := (places G X v).filter fun u => part G X u ∉ move G X
def quota := (blocked G X v).card + rbit G X v
def copies (j : ℕ) := (move G X).filter fun C => C ∉ own G X v ∧ (observe G X v C).card = j
def omitted := if v ∈ X then (observe G X v (part G X v)).card else 0

def view : Layout (Finset V) where
  own := own G X v
  double := copies G X v 2
  single := copies G X v 1
  ad := disjoint_left.mpr fun _ h h' => (mem_filter.mp h').2.1 h
  asg := disjoint_left.mpr fun _ h h' => (mem_filter.mp h').2.1 h
  ds := disjoint_left.mpr fun _ h h' => by
    have := (mem_filter.mp h).2.2
    have := (mem_filter.mp h').2.2
    omega
  r := rbit G X v
  g := quota G X v

def needed := (WoW389.Tree.rows G X).filter fun x =>
  (x ∉ X ∨ part G X x ∈ move G X) ∧ quota G X x ≤ 1

omit [Fintype V] in
theorem places_sub : places G X v ⊆ ends G X v := (can_take G X v).choose_spec.1

omit [Fintype V] in
theorem places_card : (places G X v).card = takeN G X v := (can_take G X v).choose_spec.2

omit [Fintype V] in
theorem places_out : v ∉ places G X v :=
  fun hv => (mem_filter.mp (places_sub G X v hv)).2.ne rfl

omit [Fintype V] in
theorem marked : mark X v ≤ 1 := by unfold mark; split <;> omega

omit [Fintype V] in
theorem nonmate_in (hv : v ∈ X) : nonmate G X v = cnt G v X := by simp [nonmate,mark,hv]

theorem row_iff : v ∈ WoW389.Tree.rows G X ↔ 2 ≤ nonmate G X v := by
  by_cases h : v ∈ X <;> simp [WoW389.Tree.rows,rich,nonmate,mark,h]; omega

omit [Fintype V] in
theorem tally (hv : 2 ≤ nonmate G X v) :
    takeN G X v = levelK G X v + 1 - mark X v := by
  have := marked X v
  unfold levelK takeN
  unfold nonmate at *
  omega

theorem rbit_le : rbit G X v ≤ mark X v := by
  unfold rbit rn mark
  split_ifs <;> omega

variable {C : Finset V}

theorem observe_sub (hc : C ∈ move G X) : observe G X v C ⊆ C := by
  intro u hu
  obtain ⟨hy,he⟩ := mem_filter.mp hu
  exact (part_eq G X (move_mem G X hc).1).mpr
    ⟨(mem_filter.mp (places_sub G X v hy)).1,he⟩

theorem omitted_le (hv : v ∉ X ∨ part G X v ∈ move G X) : omitted G X v ≤ rbit G X v := by
  by_cases hx : v ∈ X
  · have hm := hv.resolve_left (not_not.mpr hx)
    have hs : observe G X v (part G X v) ⊆ (part G X v).erase v := by
      intro u hu
      refine mem_erase.mpr ⟨?_,observe_sub G X v hm hu⟩
      rintro rfl
      exact places_out G X _ (mem_filter.mp hu).1
    have h1 := card_le_card hs
    rw [card_erase_of_mem (part_self G X hx)] at h1
    have h2 := (move_mem G X hm).2.1
    rw [omitted,rbit,ite_eq_left hx,ite_eq_left hx,rn]
    split <;> omega
  simp [omitted,rbit,hx]

theorem place_equality (h : v ∉ X ∨ part G X v ∈ move G X) :
    (blocked G X v).card + omitted G X v + 2*(copies G X v 2).card +
      (copies G X v 1).card = (places G X v).card := by
  let n := fun C => (observe G X v C).card
  let O := own G X v
  let D := copies G X v
  let M := move G X
  have h1 : ∑ C ∈ M, n C = ((places G X v).filter fun u => part G X u ∈ M).card := by
    unfold n observe
    rw [sum_card_fiberwise_eq_card_filter]
  have h2 := card_filter_add_card_filter_not (s := places G X v) (fun u => part G X u ∈ M)
  have h3 : ∀ C ∈ M, n C =
      (if C ∈ O then n C else 0) +
      (if C ∉ O ∧ n C = 2 then 2 else 0) +
      (if C ∉ O ∧ n C = 1 then 1 else 0) := by
    intro C hc
    have hC : n C ≤ 2 := (card_le_card (observe_sub G X v hc)).trans (move_mem G X hc).2.1
    by_cases h : C ∈ O
    · simp [h]
    simp only [h,not_false_eq_true,true_and,↓reduceIte]
    split_ifs <;> omega
  have h4 : ∑ C ∈ M, (if C ∈ O then n C else 0) = omitted G X v := by
    by_cases hv : v ∈ X
    · have hh : part G X v ∈ M := h.resolve_left (not_not.mpr hv)
      simp [O,own,hv,omitted,n,hh]
    · simp [O,own,hv,omitted]
  rw [sum_congr rfl h3,sum_add_distrib,sum_add_distrib,h4,← sum_filter,← sum_filter] at h1
  change omitted G X v + ∑ _ ∈ D 2, (2:ℕ) + ∑ _ ∈ D 1, (1:ℕ) = _ at h1
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,Nat.cast_id] at h1
  change _ + (blocked G X v).card = _ at h2
  unfold D at h1
  omega

theorem valid_view (hv : v ∈ needed G X) :
    (view G X v).Valid (mark X v) (levelK G X v) (blocked G X v).card (omitted G X v) := by
  obtain ⟨h0,h1,h2⟩ := mem_filter.mp hv
  have he := place_equality G X v h1
  have hx := (row_iff G X v).mp h0
  rw [places_card,tally G X v hx] at he
  refine ⟨marked X v,le_min hx (by decide),min_le_right _ _,?_,rbit_le G X v,
    omitted_le G X v h1,rfl,h2,he⟩
  by_cases h : v ∈ X <;> simp [view,own,mark,h]

theorem own_code (hv : v ∈ needed G X) (hc : C ∈ own G X v) :
    code G X C = label (levelK G X v) (rbit G X v) := by
  have hx : v ∈ X := by by_contra h; simp [own,h] at hc
  have he : C = part G X v := by simpa [own,hx] using hc
  subst C
  have hm := (mem_filter.mp hv).2.1.resolve_left (not_not.mpr hx)
  have h1 := (move_mem G X hm).2.1
  have h2 := parts_pos G X (move_mem G X hm).1
  by_cases hs : (part G X v).card=1
  · rw [move_single G X hm hs (part_self G X hx)]
    simp [label,levelK,nonmate_in G X v hx,rbit,rn,hs,tag,min_assoc]
  · simp [code,hs,label,rbit,rn,hx,show 2 ≤ (part G X v).card by omega]

theorem double_code (hc : C ∈ copies G X v 2) : code G X C = 0 := by
  obtain ⟨h,_,e⟩ := mem_filter.mp hc
  have he := card_le_card (observe_sub G X v h)
  simp [code,show C.card≠1 by omega]

theorem view_size (hv : v ∈ needed G X) :
    (view G X v).row.SizeOK (H (code G X)) := by
  intro C hc
  rcases (view G X v).categories hc with h|h|h
  · have hr : rbit G X v ≤ 1 := (rbit_le G X v).trans (marked X v)
    rw [H,own_code G X v hv h]
    change C ∈ own G X v at h
    simp only [Layout.row,view,h,↓reduceIte]
    rcases (show rbit G X v = 0 ∨ rbit G X v = 1 by omega) with e|e
    · rw [e]
      exact ⟨le_rfl,(height_bounds _).1⟩
    · rw [e]; simp [height,label]
  · rw [(view G X v).double_j h,H,double_code G X v h]; decide
  · rw [(view G X v).single_j h]
    exact ⟨le_rfl,(height_bounds _).1⟩

#print axioms valid_view
#print axioms view_size
end
end WoW389.Anchor
