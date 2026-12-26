import Active389
import Bucket389

/-! At most 23 neighbour positions, plus the centre when it belongs to the seed.
A retained group with four such positions never needs a quota. -/
open Finset SimpleGraph
namespace WoW389.Tree
noncomputable section
open Pri Pri.Arith
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (X : Finset V)

def mark (v : V) : ℕ := if v ∈ X then 1 else 0
def clip (v : V) := min (cnt G v X) 23
omit [Fintype V] [DecidableEq V] in
theorem select (v : V) : ∃ Z ⊆ ends G X v, Z.card = clip G X v :=
  exists_subset_card_eq (min_le_left _ _)

def pick (v : V) := (select G X v).choose
def slots (v : V) := if v ∈ X then insert v (pick G X v) else pick G X v

def buckets (v : V) := (slots G X v).image (part G X)
def fiber (v : V) (C : Finset V) := (slots G X v).filter fun z => part G X z = C
def size (v : V) (C : Finset V) := (fiber G X v C).card

def force (v : V) := if v ∈ X then
    if size G X v (part G X v) = 1 then {part G X v} else buckets G X v
  else ∅

def request (v : V) := Row.make (buckets G X v) (size G X v) (force G X v)

def small := (rows G X).filter fun v => ∀ C ∈ buckets G X v, size G X v C ≤ 3

omit [Fintype V] [DecidableEq V] in
theorem pick_sub (v : V) : pick G X v ⊆ ends G X v := (select G X v).choose_spec.1

omit [Fintype V] in
theorem slots_case (v : V) {u : V} (hu : u ∈ slots G X v) :
    u ∈ X ∧ (u = v ∨ G.Adj v u) := by
  have h : u = v ∧ v ∈ X ∨ u ∈ pick G X v := by
    unfold slots at hu
    split at hu
    next hv => exact (mem_insert.mp hu).imp (fun h => ⟨h,hv⟩) id
    next => exact Or.inr hu
  rcases h with ⟨rfl,hx⟩|h
  · exact ⟨hx,Or.inl rfl⟩
  · exact (mem_filter.mp (pick_sub G X v h)).imp_right Or.inr

theorem slot_total (v : V) : ∑ C ∈ buckets G X v, size G X v C = clip G X v + mark X v := by
  have hs : Set.MapsTo (part G X) (slots G X v : Set V) (buckets G X v : Set (Finset V)) :=
    fun _ h => mem_image_of_mem _ h
  have he : (pick G X v).card = clip G X v := (select G X v).choose_spec.2
  have hn : v ∉ pick G X v := fun h => (mem_filter.mp (pick_sub G X v h)).2.ne rfl
  unfold size fiber
  rw [← card_eq_sum_card_fiberwise hs]
  by_cases hv : v ∈ X <;> simp [slots,mark,hv,hn,he]

theorem bucket_part {v : V} {C : Finset V} (hc : C ∈ buckets G X v) :
    C ∈ parts G X ∧ 1 ≤ size G X v C := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
  exact ⟨mem_image_of_mem _ (slots_case G X _ hu).1,
    card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩⟩

theorem size_le_card {v : V} {C : Finset V} (hc : C ∈ buckets G X v) :
    size G X v C ≤ C.card := by
  apply card_le_card
  intro u hu
  obtain ⟨h,h'⟩ := mem_filter.mp hu
  exact (part_eq G X (bucket_part G X hc).1).mpr ⟨(slots_case G X _ h).1,h'⟩

theorem own_bucket {v : V} (hv : v ∈ X) : part G X v ∈ buckets G X v :=
  mem_image_of_mem _ (by simp [slots,hv])

theorem profile {v : V} (hv : v ∈ small G X) :
    ∃ u, (request G X v).Profile (mark X v) (clip G X v) u := by
  obtain ⟨hr,hq⟩ := mem_filter.mp hv
  refine ⟨_,Row.make_profile _ _ _ (fun C hc => ⟨(bucket_part G X hc).2,hq C hc⟩)
    (slot_total G X v) ?_ (min_le_right _ _) ?_⟩
  · rcases mem_union.mp hr with h|h
    · obtain ⟨hu,he⟩ := mem_filter.mp h
      rw [mark,ite_eq_left hu,clip]
      omega
    · have he := (mem_filter.mp h).2
      unfold clip
      omega
  · unfold mark force
    by_cases h : v ∈ X
    · rw [ite_eq_left h,ite_eq_left h]
      refine Or.inr ⟨rfl,?_⟩
      split
      next he => exact Or.inr ⟨_,own_bucket G X h,he,rfl⟩
      next => exact Or.inl rfl
    · simp [h]

theorem size_ok {v : V} (hv : v ∈ small G X) : (request G X v).SizeOK ht := by
  intro C hc
  have h := Row.scope_sub _ _ _ hc
  exact ⟨(bucket_part G X h).2,le_min (size_le_card G X h) ((mem_filter.mp hv).2 C h)⟩

theorem requested_fee {v : V} (hv : v ∈ small G X) :
    (request G X v).fee J ≤ due (mark X v) (cnt G v X) := by
  obtain ⟨u,h⟩ := profile G X hv
  simpa only [clip,due_clip] using Row.fee_bound _ h

#print axioms requested_fee
end
end WoW389.Tree
