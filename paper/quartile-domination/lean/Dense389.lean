import Incidence389
open Finset
namespace WoW389
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
variable (R : Finset X) (P : Finset Y) (N : X → Finset Y)

def volume (A : Finset X) (B : Finset Y) (E : X → Finset Y) :=
  ∑ a ∈ A, (E a ∩ B).card

omit [DecidableEq X] in
theorem flip_volume :
    volume R P N = ∑ v ∈ P, (R.filter fun a => v ∈ N a).card := by
  unfold volume
  simp only [card_filter]
  rw [sum_comm (s := P)]
  refine sum_congr rfl fun a _ => ?_
  rw [← card_filter]
  exact congrArg card (by ext; simp [and_comm])

theorem dense (h : R.card + 2*P.card < volume R P N) :
    ∃ D ⊆ P, D.card < (covered R N D).card := by
  let val := fun z : Finset X × Finset Y => volume z.1 z.2 N - (z.1.card+2*z.2.card)
  let L := R.powerset ×ˢ P.powerset
  have hmem : (R,P) ∈ L := by simp [L]
  obtain ⟨top,htop,hmax⟩ := exists_max_image L val ⟨_,hmem⟩
  let M := L.filter fun z => val z = val top
  obtain ⟨⟨A,B⟩,hab',hmin⟩ := exists_min_image M (fun z => z.1.card+z.2.card)
    ⟨top,mem_filter.mpr ⟨htop,rfl⟩⟩
  obtain ⟨hab,heq⟩ := mem_filter.mp hab'
  have hm : ∀ z ∈ L, val z ≤ val (A,B) := fun z hz => (hmax z hz).trans_eq heq.symm
  have hp : 0 < val (A,B) := (show 0 < val (R,P) from Nat.sub_pos_of_lt h).trans_le (hm _ hmem)
  have hF := mem_product.mp hab
  have ha := mem_powerset.mp hF.1
  have hb := mem_powerset.mp hF.2
  have hvol : A.card+2*B.card < volume A B N := by
    change 0 < volume A B N - (A.card+2*B.card) at hp
    omega
  have better : ∀ A' ⊆ A, ∀ B' ⊆ B, A'.card+B'.card < A.card+B.card →
      volume A' B' N + (A.card+2*B.card) <
      volume A B N + (A'.card+2*B'.card) := by
    intro A' hA B' hB lt
    have hh : (A',B') ∈ L := mem_product.mpr
      ⟨mem_powerset.mpr (hA.trans ha),mem_powerset.mpr (hB.trans hb)⟩
    have hz := lt_of_le_of_ne (hm _ hh) (fun e => not_le.mpr lt (hmin (A',B')
      (mem_filter.mpr ⟨hh,e.trans heq⟩)))
    change volume A' B' N - (A'.card+2*B'.card) < volume A B N - (A.card+2*B.card) at hz
    omega
  have hne : B.Nonempty := by
    by_contra! he
    simp [he,volume] at hvol
  have h2 : ∀ a ∈ A, 2 ≤ (N a ∩ B).card := by
    intro a he
    have hl := better (A.erase a) (erase_subset _ _) B Subset.rfl (by have := card_erase_lt_of_mem he; omega)
    rw [card_erase_of_mem he] at hl
    have hz := add_sum_erase A (fun i => (N i ∩ B).card) he
    unfold volume at hl
    have := card_pos.mpr (show A.Nonempty from ⟨_,he⟩)
    omega
  have h3 : ∀ v ∈ B, 3 ≤ (A.filter fun a => v ∈ N a).card := by
    intro v he
    have hl := better A Subset.rfl (B.erase v) (erase_subset _ _) (by have := card_erase_lt_of_mem he; omega)
    rw [card_erase_of_mem he,flip_volume,flip_volume] at hl
    have hz := add_sum_erase B (fun i => (A.filter fun a => i ∈ N a).card) he
    have := card_pos.mpr hne
    omega
  obtain ⟨D,hD,hk⟩ := incidence A B N h2 hne h3
  exact ⟨D,hD.trans hb,hk.trans_le (card_le_card (filter_subset_filter _ ha))⟩

end WoW389
#print axioms WoW389.dense
