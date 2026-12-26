import AnchorLocal389
import Active389

/-! The isolated or one-edge exchanges pay for the residual charge of every component. -/
open Finset SimpleGraph
namespace WoW389.Anchor
noncomputable section
open Pri Pri.Arith WoW389.Tree
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (X : Finset V) {C : Finset V}

def move := (active G X).filter fun C => C.card ≤ 2
def code (C : Finset V) := if C.card=1 then ∑ u ∈ C, tag (cnt G u X) else 0
def rn (u : V) := if 2 ≤ (part G X u).card then 1 else 0
def targetV (u : V) := earn (cnt G u X) (rn G X u)
def edgeCost (e : V) := anchor + ∑ u ∈ ends G X e, tau (cnt G u X)
def goodPart (C : Finset V) := (rich G X).filter fun x => part G X x = C

theorem move_mem (hc : C ∈ move G X) :
    C ∈ parts G X ∧ C.card ≤ 2 ∧ C.card = (branches G X C).card+1 ∧ C ⊆ rich G X := by
  obtain ⟨h,hc⟩ := mem_filter.mp hc
  obtain ⟨h0,_,he,hf⟩ := mem_filter.mp h
  exact ⟨h0,hc,he,hf⟩

theorem move_single (_hc : C ∈ move G X) (h : C.card = 1) {x : V} (hx : x ∈ C) :
    code G X C = tag (cnt G x X) := by
  have he := eq_of_subset_of_card_le (singleton_subset_iff.mpr hx) (by simp [h])
  rw [← he,code]
  simp

theorem code_range (hc : C ∈ move G X) : code G X C ≤ 3 := by
  by_cases hs : C.card=1
  · obtain ⟨x,hx⟩ := card_pos.mp (parts_pos G X (move_mem G X hc).1)
    rw [move_single G X hc hs hx]
    exact (tag_small (mem_filter.mp ((move_mem G X hc).2.2.2 hx)).2).2
  simp [code,hs]

theorem goodPart_sub (hc : C ∈ parts G X) : goodPart G X C ⊆ C := by
  intro x hx
  obtain ⟨hz,he⟩ := mem_filter.mp hx
  exact (part_eq G X hc).mpr ⟨(mem_filter.mp hz).1,he⟩

theorem part_cover (hc : C ∈ parts G X) (hp : 2 ≤ C.card) :
    C = (branches G X C).biUnion (ends G X) := by
  apply Subset.antisymm
  · intro u hu
    obtain ⟨e,he,had⟩ := incident G X hc hp hu
    exact mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨((part_eq G X hc).mp hu).1,had.symm⟩⟩
  · intro x hx
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    exact edge_sub G X he hx

theorem covered_sum (hc : C ∈ parts G X) (hp : 2 ≤ C.card) (f : V → ℕ) :
    ∑ u ∈ C, f u ≤ ∑ e ∈ branches G X C, ∑ u ∈ ends G X e, f u := by
  have h : ∀ e ∈ branches G X C, ∑ u ∈ ends G X e, f u =
      ∑ u ∈ C, if u ∈ ends G X e then f u else 0 := by
    intro e he
    rw [← sum_filter]
    have eq : C.filter (· ∈ ends G X e) = ends G X e := by
      ext u
      exact mem_filter.trans ⟨And.right, fun hu => ⟨edge_sub G X he hu,hu⟩⟩
    rw [eq]
  rw [sum_congr rfl h,sum_comm]
  refine sum_le_sum ?_
  intro u hu
  obtain ⟨e,he,hue⟩ := mem_biUnion.mp ((part_cover G X hc hp) ▸ hu :
    u ∈ (branches G X C).biUnion (ends G X))
  exact le_trans (ite_eq_left hue).ge (single_le_sum (f := fun z => if u ∈ ends G X z then f u else 0) (fun _ _ => Nat.zero_le _) he)

theorem enough_tau (hc : C ∈ parts G X) (hp : 2 ≤ C.card)
    (hr : C ⊆ rich G X) (he : 1 ≤ 2*(branches G X C).card-C.card) :
    anchor + ∑ u ∈ C, tau (cnt G u X) ≤
      ∑ e ∈ branches G X C, ∑ u ∈ ends G X e, tau (cnt G u X) := by
  let f := fun u => tau (cnt G u X)-anchor
  have eq (A : Finset V) (ha : A ⊆ C) :
      ∑ u ∈ A, tau (cnt G u X) = A.card*anchor + ∑ u ∈ A, f u := by
    have hm : ∀ u ∈ A, tau (cnt G u X) = anchor+f u :=
      fun _ hu => (Nat.add_sub_of_le (tau_bounds (mem_filter.mp (hr (ha hu))).2).1).symm
    rw [sum_congr rfl hm,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id]
  have hh : ∀ e ∈ branches G X C, ∑ u ∈ ends G X e, tau (cnt G u X) =
      2*anchor + ∑ u ∈ ends G X e, f u := by
    intro e h
    rw [eq _ (edge_sub G X h)]
    have hc' : (ends G X e).card = 2 := (is_link G X (mem_filter.mp h).1).2
    rw [hc']
  rw [eq _ (Subset.refl _),sum_congr rfl hh,sum_add_distrib,sum_const,nsmul_eq_mul,
    Nat.cast_id,← add_assoc]
  refine add_le_add ?_ (covered_sum G X hc hp f)
  rw [← mul_assoc,mul_comm _ 2]
  have h1 := Nat.mul_le_mul_right anchor (show C.card+1 ≤ 2*(branches G X C).card by omega)
  rw [Nat.succ_mul] at h1
  rwa [add_comm]

theorem payment (hc : C ∈ parts G X) :
    ∑ u ∈ goodPart G X C, targetV G X u ≤
      (if C ∈ move G X then goal (code G X C) else 0) +
        ∑ e ∈ branches G X C, edgeCost G X e := by
  let E := branches G X C
  let Z := goodPart G X C
  have ha : Z ⊆ C := goodPart_sub G X hc
  have hb : C.card ≤ E.card+1 := size_le G X hc
  have hz : Z.card ≤ C.card := card_le_card ha
  by_cases hp : 2 ≤ C.card
  · have h1 : ∀ u ∈ Z, targetV G X u ≤ anchor + tau (cnt G u X) := by
      intro u hu
      rw [targetV,rn,(mem_filter.mp hu).2,ite_eq_left hp]
      exact earn_le (mem_filter.mp (mem_filter.mp hu).1).2
    have h2 := sum_le_sum h1
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at h2
    have h3 := sum_le_sum_of_subset_of_nonneg (f := fun u => tau (cnt G u X))
      ha (fun _ _ _ => Nat.zero_le _)
    have t := h2.trans (Nat.add_le_add le_rfl h3)
    unfold edgeCost
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id]
    have h4 := covered_sum G X hc hp (fun u => tau (cnt G u X))
    by_cases hu : Z.card ≤ E.card
    · have h5 := Nat.mul_le_mul_right anchor hu
      unfold E at h5
      exact t.trans (le_trans (add_le_add h5 h4) (Nat.le_add_left _ _))
    have hf : C ⊆ rich G X := by
      rw [← eq_of_subset_of_card_le ha (by omega)]
      exact filter_subset _ _
    have h5 : Z.card*anchor = E.card*anchor + anchor := by
      rw [show Z.card = E.card + 1 by omega,Nat.succ_mul]
    rw [h5] at t
    by_cases hl : C.card ≤ 2
    · have hm : C ∈ move G X := mem_filter.mpr
        ⟨mem_filter.mpr ⟨hc,by omega,show C.card = E.card+1 by omega,hf⟩,hl⟩
      have hx : goal (code G X C) = anchor := by
        rw [code,ite_eq_right (by omega)]; rfl
      rw [ite_eq_left hm,hx]
      unfold E Z at t
      omega
    · have h6 := enough_tau G X hc hp hf (show 1 ≤ 2*E.card-C.card by omega)
      unfold E Z at t
      omega
  by_cases hs : Z = ∅
  · change ∑ u ∈ Z, _ ≤ _
    simp [hs]
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hs
  have he := eq_of_subset_of_card_le (singleton_subset_iff.mpr (ha hx)) (by simp; omega)
  have hz' := eq_of_subset_of_card_le (singleton_subset_iff.mpr hx) (by simp; omega)
  have h0 : C ⊆ rich G X := by rw [← he]; exact singleton_subset_iff.mpr (mem_filter.mp hx).1
  have he0 : (branches G X C).card=0 := by
    rw [card_eq_zero]
    refine eq_empty_of_forall_notMem fun e h => ?_
    have h1 := card_le_card (edge_sub G X h)
    have h2 : (ends G X e).card = 2 := (is_link G X (mem_filter.mp h).1).2
    omega
  have hm : C ∈ move G X :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hc,by omega,by rw [he0,← he,card_singleton],h0⟩,by omega⟩
  change ∑ u ∈ Z, _ ≤ _
  have hC : C.card = 1 := by rw [← he,card_singleton]
  rw [← hz',sum_singleton,ite_eq_left hm,move_single G X hm hC (ha hx),targetV,rn,
    (mem_filter.mp hx).2,ite_eq_right hp]
  exact le_trans (by simp [earn,discount] : earn _ 0 ≤ goal _) (Nat.le_add_right _ _)

theorem payment_all :
    ∑ u ∈ rich G X, targetV G X u ≤
      ∑ C ∈ move G X, goal (code G X C) + ∑ e ∈ links G X, edgeCost G X e := by
  have hr : Set.MapsTo (part G X) (rich G X : Set V) (parts G X : Set (Finset V)) :=
    fun _ hx => mem_image_of_mem _ (mem_filter.mp hx).1
  have he : Set.MapsTo (host G X) (links G X : Set V) (parts G X : Set (Finset V)) :=
    fun _ hx => host_mem G X hx
  have ha : move G X = (parts G X).filter fun C => C ∈ move G X := by
    ext C
    rw [mem_filter]
    exact ⟨fun h => ⟨(move_mem G X h).1,h⟩,And.right⟩
  rw [ha,sum_filter,← sum_fiberwise_of_maps_to hr (targetV G X),
    ← sum_fiberwise_of_maps_to he (edgeCost G X),← sum_add_distrib]
  exact sum_le_sum (fun _ hc => payment G X hc)

#print axioms payment_all
end
end WoW389.Anchor
