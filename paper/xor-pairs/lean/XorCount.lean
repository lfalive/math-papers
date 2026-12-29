import XorClassify
namespace XorOrbit
open Finset
variable {A : Finset ℕ} {r s x : ℕ}

/-- Count missing neighbours instead of enumerating affine squares. -/
def loss (A : Finset ℕ) (r : ℕ) := (holes A r).card
def shifted (S : Finset ℕ) (r : ℕ) := S.image (fun x => x ^^^ r)

theorem shifted_mem {S : Finset ℕ} : x ∈ shifted S r ↔ x ^^^ r ∈ S := by
  rw [shifted,mem_image]
  constructor
  · rintro ⟨p,hp,rfl⟩
    rwa [cancel]
  exact fun h => ⟨_,h,cancel _ _⟩

theorem minus_triangle (A : Finset ℕ) (r s : ℕ) :
    holes A (r ^^^ s) ⊆ holes A r ∪ shifted (holes A s) r := by
  intro x hx
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  rw [mem_union,shifted_mem]
  by_cases h : x ^^^ r ∈ A
  · exact Or.inr (mem_filter.mpr ⟨h,by rwa [Nat.xor_assoc]⟩)
  exact Or.inl (mem_filter.mpr ⟨hx,h⟩)

theorem triangle_size (A : Finset ℕ) (r s : ℕ) :
    (holes A r ∪ shifted (holes A s) r).card = loss A r + loss A s := by
  have hd : Disjoint (holes A r) (shifted (holes A s) r) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_filter.mp hx).2 (mem_filter.mp (shifted_mem.mp hy)).1
  have hi : Function.Injective (fun x : ℕ => x ^^^ r) := by
    intro x y h
    have hh := congrArg (fun u => u ^^^ r) h
    simpa only [cancel] using hh
  rw [card_union_of_disjoint hd,shifted,card_image_of_injective _ hi]
  rfl

theorem triangle (A : Finset ℕ) (r s : ℕ) :
    loss A (r ^^^ s) ≤ loss A r + loss A s :=
  (card_le_card (minus_triangle A r s)).trans_eq (triangle_size A r s)

theorem grid_eq : Grid A r s ↔ loss A (r ^^^ s) = loss A r + loss A s := by
  rw [← triangle_size]
  change Grid A r s ↔ (holes A (r ^^^ s)).card = _
  constructor
  · intro g
    apply congrArg Finset.card
    apply Subset.antisymm (minus_triangle _ _ _)
    intro u hu
    rcases mem_union.mp hu with hu|hu
    · have hh := hline g hu
      apply mem_filter.mpr
      rw [Nat.xor_comm r s,←Nat.xor_assoc]
      exact ⟨(mem_filter.mp hu).1,(mem_filter.mp hh).2⟩
    obtain ⟨hh,hn⟩ := mem_filter.mp (shifted_mem.mp hu)
    have hv := (g.cover _ hh).resolve_right hn
    rw [cancel] at hv
    exact mem_filter.mpr ⟨hv,by rwa [←Nat.xor_assoc]⟩
  intro e
  have ht := eq_of_subset_of_card_le (minus_triangle A r s) e.ge
  have hr (u) (hu : u ∈ A) (hn : u ^^^ s ∉ A) : u ^^^ r ∈ A ∧ u ^^^ r ^^^ s ∉ A := by
    have h : u ^^^ r ∈ holes A (r ^^^ s) := by
      rw [ht,mem_union,shifted_mem,cancel]
      exact Or.inr (mem_filter.mpr ⟨hu,hn⟩)
    have ha := (mem_filter.mp h).1
    have ht' : holes A (s ^^^ r) = holes A s ∪ shifted (holes A r) s := by
      apply eq_of_subset_of_card_le (minus_triangle A s r)
      rw [triangle_size,Nat.xor_comm s r,e,triangle_size,Nat.add_comm]
    have h' : u ∈ holes A (s ^^^ r) := by
      rw [ht',mem_union]
      exact Or.inl (mem_filter.mpr ⟨hu,hn⟩)
    exact ⟨ha,by rw [Nat.xor_assoc,Nat.xor_comm r s];exact (mem_filter.mp h').2⟩
  refine ⟨fun u hu => or_iff_not_imp_right.mpr (fun hn => (hr u hu hn).1),?_⟩
  intro u hu h
  exact ⟨fun hs => by
    by_contra hn
    exact (hr _ h hn).2 (by rwa [cancel]),fun hs => by
      by_contra hn
      exact (hr _ hu hn).2 hs⟩

theorem live_iff :
    loss A r < A.card ↔ ∃ x ∈ A, x ^^^ r ∈ A := by
  constructor
  · intro h
    by_contra! he
    have ht : A ⊆ holes A r := fun x hx => mem_filter.mpr ⟨hx,he x hx⟩
    exact Nat.not_lt.mpr (card_le_card ht) h
  rintro ⟨x,hx,hr⟩
  apply card_lt_card
  refine ⟨filter_subset _ _,fun he => ?_⟩
  exact (mem_filter.mp (he hx)).2 hr

theorem core_live (g : Grid A r s) :
    (core A r s).Nonempty ↔ loss A (r ^^^ s) < A.card := by
  rw [live_iff]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨ha,hr,hs⟩ := mem_filter.mp hx
    exact ⟨x,ha,by rw [← Nat.xor_assoc]; exact (g.along _ ha hr).mp hs⟩
  rintro ⟨x,hx,h⟩
  refine ⟨x,mem_filter.mpr ⟨hx,?_⟩⟩
  rcases g.cover _ hx with hr|hs
  · exact ⟨hr,(g.along _ hx hr).mpr (by rwa [Nat.xor_assoc])⟩
  exact ⟨((turn g).along _ hx hs).mpr (by rwa [Nat.xor_assoc,Nat.xor_comm s r]),hs⟩

theorem count_iff {b : ℕ} (hb : Fits A b) :
    PairwiseOn A (Three A b) ↔ ∀ r s : ℕ, r ≠ 0 → s ≠ 0 → r ≠ s →
    loss A (r ^^^ s) < A.card → loss A (r ^^^ s) < loss A r + loss A s := by
  rw [diameter_three_iff hb]
  constructor
  · intro hn a c ha hc he hl
    exact lt_of_le_of_ne (triangle _ _ _) fun eq =>
      hn ⟨a,c,ha,hc,he,grid_eq.mpr eq,(core_live (grid_eq.mpr eq)).mpr hl⟩
  rintro hh ⟨a,c,ha,hc,he,g,hg⟩
  exact (hh a c ha hc he ((core_live g).mp hg)).ne (grid_eq.mp g)

theorem sparse_overlap {b : ℕ} (hb : Fits A b)
    (h : ∀ r : ℕ, r ≠ 0 → A.card ≤ 2 * loss A r) : PairwiseOn A (Three A b) := by
  apply (count_iff hb).mpr
  intro r s hr hs _ ht
  have := h r hr
  have := h s hs
  omega

#print axioms grid_eq
#print axioms count_iff
#print axioms sparse_overlap
end XorOrbit
