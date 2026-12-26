import Bound389
open Finset
namespace WoW389.Pack
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
variable {J : Finset X} {P D : Finset Y} {N : Y → Finset X} {k b : ℕ}

variable {E : X → Finset Y}
def hitsAll (J : Finset X) (E : X → Finset Y) (D : Finset Y) :=
  ∀ x ∈ J, ∃ v ∈ D, v ∈ E x

omit [DecidableEq X] in
theorem top_up (h : hitsAll J E P) {K : Finset X} (hK : K ⊆ J) :
    ∃ C ⊆ P, hitsAll K E C ∧ C.card ≤ K.card := by
  classical
  have hp : ∀ x : K, ∃ v ∈ P, v ∈ E x.val := fun x => h _ (hK x.property)
  choose f hf using hp
  let C : Finset Y := univ.image f
  refine ⟨C,?_,?_,?_⟩
  · intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact (hf x).1
  · intro x hx
    let z : K := ⟨x,hx⟩
    exact ⟨f z,mem_image.mpr ⟨z,mem_univ _,rfl⟩,(hf z).2⟩
  · exact card_image_le.trans (by simp)

theorem sparse (h : hitsAll J E P) (hk : ∀ x ∈ J, (E x ∩ P).card ≤ k)
    (hp : ∀ v ∈ P, (meet J E v).card ≤ 2) :
    ∃ C ⊆ P, hitsAll J E C ∧ 2*volume J P E + 3*k*C.card ≤ 3*k*J.card + 2*P.card := by
  let Q := P.filter fun v => (meet J E v).card = 2
  let M := meet J E
  have hq : Q ⊆ P := filter_subset _ _
  have he : volume J P E ≤ P.card + Q.card := by
    rw [flip_volume]
    have hl : ∀ v ∈ P, (meet J E v).card ≤ 1 + if (meet J E v).card = 2 then 1 else 0 := by
      intro v hv
      have := hp v hv
      split <;> omega
    exact (sum_le_sum hl).trans (by rw [sum_add_distrib,← sum_filter]; simp [Q])
  obtain ⟨D,m⟩ := find_largest Q M (fun _ hv => (mem_filter.mp hv).2)
  have hd := m.sub.trans hq
  have hbound : ∀ x, (meet Q M x).card ≤ k := by
    intro x
    by_cases hx : x ∈ J
    · refine (card_le_card ?_).trans (hk x hx)
      intro v hv
      obtain ⟨hv,hm⟩ := mem_filter.mp hv
      exact mem_inter.mpr ⟨(mem_filter.mp hm).2,hq hv⟩
    · have hz : meet Q M x = ∅ :=
        filter_eq_empty_iff.mpr (fun v _ h => hx (mem_filter.mp h).1)
      rw [hz,card_empty]; omega
  have hl := m.bound hbound
  have hm : reached D M ⊆ J := by
    intro x hx
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hv).1
  obtain ⟨C,hc,hh,hsize⟩ := top_up h (show J \ reached D M ⊆ J from sdiff_subset)
  refine ⟨D ∪ C,union_subset hd hc,?_,?_⟩
  · intro x hx
    by_cases hm' : x ∈ reached D M
    · obtain ⟨v,hv,hmv⟩ := mem_biUnion.mp hm'
      exact ⟨v,mem_union_left _ hv,(mem_filter.mp hmv).2⟩
    · obtain ⟨v,hv,hve⟩ := hh x (mem_sdiff.mpr ⟨hx,hm'⟩)
      exact ⟨v,mem_union_right _ hv,hve⟩
  · have hs := card_le_card hm
    rw [m.size] at hs
    rw [card_sdiff_of_subset hm,m.size] at hsize
    have := card_union_le D C
    have hle : (D ∪ C).card + D.card ≤ J.card := by omega
    have ht := Nat.mul_le_mul_left (3*k) hle
    rw [Nat.mul_add] at ht
    omega

end WoW389.Pack
