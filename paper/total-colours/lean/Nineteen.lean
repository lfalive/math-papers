import Cluster
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000


def fours (H : SimpleGraph V) := univ.filter (fun i => dg H i=4)

theorem sparse_local {H : SimpleGraph V} {g : V → V} (hc : ColourBlocks H g)
    (n : ∀ t, ((fours H).filter fun i => g i=t).card ≤ 19) : ByBlock H g := by
  classical
  intro s u v ht hd t hcol
  let F := (fours H).filter fun i => g i=t
  let r (i : V) := region H (u i) (v i) ∩ F
  have size (i) (hi : i ∈ s) : 5 ≤ (r i).card := by
    obtain ⟨hu,hv,hw,huv,huw,hvw,a,b,c,d,hua,hub,hab,_,_,_,ha,hb,_,_,hav,hbv,haw,hbw,_⟩ := ht _ hi
    let S : Finset V := {u i,v i,i,a,b}
    have he : S.card=5 := by
      simp [S,huv.ne,huw.ne,hvw.ne,hua.ne,hub.ne,hav.symm,hbv.symm,haw.symm,hbw.symm,hab.ne]
    rw [←he]
    apply card_le_card
    intro z hz
    simp only [r,region,F,fours,mem_inter,mem_union,mem_neighborFinset,mem_filter,mem_univ,true_and]
    simp only [S,mem_insert,mem_singleton] at hz
    have gu : g (u i)=t := (hc _ _ huw (by omega) (by omega)).trans (hcol i hi)
    have gv : g (v i)=t := (hc _ _ hvw (by omega) (by omega)).trans (hcol i hi)
    have ga : g a=t := (hc _ _ hua.symm (by omega) (by omega)).trans gu
    have gb : g b=t := (hc _ _ hub.symm (by omega) (by omega)).trans gu
    have gi := hcol i hi
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact ⟨.inr huv.symm,hu,gu⟩
    · exact ⟨.inl huv,hv,gv⟩
    · exact ⟨.inl huw,hw,gi⟩
    · exact ⟨.inl hua,ha,ga⟩
    exact ⟨.inl hub,hb,gb⟩
  have hdis : (s : Set V).PairwiseDisjoint r := by
    intro i hi j hj hne
    exact (hd hi hj hne).mono (inter_subset_left) (inter_subset_left)
  have hsub : s.biUnion r ⊆ F := by
    intro x hx
    obtain ⟨i,_,hm⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp hm).2
  have hle : s.card*5 ≤ (s.biUnion r).card := by
    rw [card_biUnion hdis]
    simpa using sum_le_sum size
  have hh := card_le_card hsub
  have nn : F.card ≤ 19 := n t
  omega

#print axioms sparse_local
end
end ClackyTLIR.Split
