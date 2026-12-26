import Extra389
open Finset
namespace WoW389
open Block
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
variable {K R : Finset X} {D P : Finset Y} {E N : X → Finset Y} {b : Y}
variable (m : Mark K R D P E N b)
include m

theorem Mark.both {U : Finset Y} {x r : X} (hu : Part K R D E U)
    (hx : x ∈ K \ R) (hs : E x ⊆ U) (hr : r ∈ rows R E U) :
    ∃ Z ⊆ U, (rows ((K \ R).erase x) E Z).card + 1 = Z.card ∧
      (∃ a ∈ E x, a ∈ Z) ∧ ∃ v ∈ E r, v ∈ Z := by
  let T := (K \ R).erase x
  have hk : x ∈ K := (mem_sdiff.mp hx).1
  have hT : T ⊆ K \ R := erase_subset _ _
  have hf := m.black.restrict hT
  have hc : shut T E U := fun y hy => hu.closed y (hT hy)
  have ht : (rows T E U).card + 2 = U.card := by
    have he : rows T E U = (rows (K \ R) E U).erase x := by
      ext y
      simp only [rows,T,mem_erase,mem_filter]
      tauto
    rw [he,card_erase_of_mem (show x ∈ rows (K \ R) E U from mem_filter.mpr ⟨hx,hs⟩)]
    have := hu.tree
    have := card_le_card hs
    rw [m.fr.pair x hk] at this
    omega
  obtain ⟨W,hw,cw,tw,sw⟩ := tree_split hf hc (by omega)
  let Q := U \ W
  have hq : Q ⊆ U := sdiff_subset
  have tq : (rows T E Q).card + 1 = Q.card := by
    have := card_sdiff_of_subset hw
    unfold Q
    omega
  have hd : Disjoint W Q := disjoint_sdiff_self_right
  have he : W ∪ Q = U := union_sdiff_of_subset hw
  obtain ⟨y,hy,a,ha,v,hv,hay,hvy,hys⟩ := m.crossing hu
    (show W.Nonempty from card_pos.mp (by omega))
    (show Q.Nonempty from card_pos.mp (by omega)) hd he
  have hxy : y = x ∨ y = r := by
    by_cases h : y ∈ R
    · right
      obtain ⟨z,hz⟩ := card_eq_one.mp (show (rows R E U).card = 1 from
        le_antisymm hu.internal (card_pos.mpr ⟨r,hr⟩))
      have h1 : y ∈ rows R E U := mem_filter.mpr ⟨h,hys⟩
      rw [hz,mem_singleton] at h1 hr
      exact h1.trans hr.symm
    · left
      by_contra ne
      have hyT : y ∈ T := mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨hy,h⟩⟩
      exact disjoint_left.mp hd (cw y hyT (m.fr.pair y hy) a hay ha hvy) hv
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (E x).card from by rw [m.fr.pair x hk]; decide)
  obtain ⟨d,hd'⟩ := card_pos.mp (show 0 < (E r).card from by
    rw [m.fr.pair r (m.sub (mem_filter.mp hr).1)]; decide)
  have hp' : p ∈ W ∪ Q := he.symm ▸ hs hp
  have hd'' : d ∈ W ∪ Q := he.symm ▸ (mem_filter.mp hr).2 hd'
  rcases hxy with rfl|rfl
  · rcases mem_union.mp hd'' with hw'|hq'
    · exact ⟨W,hw,tw,⟨a,hay,ha⟩,d,hd',hw'⟩
    · exact ⟨Q,hq,tq,⟨v,hvy,hv⟩,d,hd',hq'⟩
  · rcases mem_union.mp hp' with hw'|hq'
    · exact ⟨W,hw,tw,⟨p,hp,hw'⟩,a,hay,ha⟩
    · exact ⟨Q,hq,tq,⟨p,hp,hq'⟩,v,hvy,hv⟩
end WoW389
