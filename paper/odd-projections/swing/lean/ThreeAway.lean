import Parallel
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1200000

namespace PlanePair


variable {S : Finset P3} {u v : P3} {a b : ℝ}

theorem three (T : Finset P3) (h : T.card ≤ 3) :
    ∃ p q r : P3, ∀ t ∈ T, t = p ∨ t = q ∨ t = r := by
  have h' : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 ∨ T.card = 3 := by omega
  rcases h' with e|e|e|e
  · exact ⟨0,0,0,by simp [card_eq_zero.mp e]⟩
  · obtain ⟨x,rfl⟩ := card_eq_one.mp e
    exact ⟨x,x,x,by simp⟩
  · obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp e
    exact ⟨x,y,y,by simp⟩
  · obtain ⟨x,y,z,_,_,_,rfl⟩ := card_eq_three.mp e
    exact ⟨x,y,z,by simp⟩

theorem fits (T : Finset P3) (h : T.card ≤ 3) :
    ∃ v : P3, v ≠ 0 ∧ ∃ b : ℝ, ∀ p ∈ T, inner ℝ p v = b := by
  obtain ⟨p,q,r,H⟩ := three T h
  obtain ⟨v,hv,hq,hr⟩ := commonOrthogonal3 (q-p) (r-p)
  rw [inner_sub_left, sub_eq_zero] at hq hr
  refine ⟨v,hv,inner ℝ p v,?_⟩
  intro t ht
  rcases H t ht with rfl|rfl|rfl
  · rfl
  · exact hq
  · exact hr

theorem outside_three (hs : S.Nonempty) (hu : u ≠ 0)
    (h : (S.filter (fun p => inner ℝ p u ≠ a)).card ≤ 3) : success S := by
  obtain ⟨v,hv,b,hb⟩ := fits _ h
  apply twin (a := a) (b := b) hs hu hv
  intro p hp
  exact or_iff_not_imp_left.mpr (fun e => hb _ (mem_filter.mpr ⟨hp,e⟩))

theorem small (hs : S.Nonempty) (h : S.card ≤ 6) : success S := by
  obtain ⟨A,hA,he⟩ := le_card_iff_exists_subset_card.mp
    (show S.card - 3 ≤ S.card by omega)
  obtain ⟨u,hu,a,ha⟩ := fits A (by omega)
  apply outside_three (a := a) hs hu
  refine le_trans (card_le_card (t := S \ A) ?_) ?_
  · intro p hp
    obtain ⟨hp,e⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨hp,fun ha' => e (ha p ha')⟩
  · rw [card_sdiff_of_subset hA];omega

theorem two_planes_set (T : Set P3) (hfin : T.Finite) (hs : T.Nonempty)
    (hu : u ≠ 0) (hv : v ≠ 0) (h : ∀ p ∈ T, inner ℝ p u = a ∨ inner ℝ p v = b) :
    ∃ z : P3, z ≠ 0 ∧ Odd (Set.image (fun p => inner ℝ p z) T).ncard := by
  have hne : hfin.toFinset.Nonempty := ⟨hs.choose,hfin.mem_toFinset.mpr hs.choose_spec⟩
  obtain ⟨z,hz,ho⟩ := twin (a := a) (b := b) hne hu hv (fun p hp => h p (hfin.mem_toFinset.mp hp))
  rw [←Set.ncard_coe_finset,coe_image,hfin.coe_toFinset] at ho
  exact ⟨z,hz,ho⟩

theorem exceptions_set (T : Set P3) (hfin : T.Finite) (hs : T.Nonempty)
    (hu : u ≠ 0) (h : {p ∈ T | inner ℝ p u ≠ a}.ncard ≤ 3) :
    ∃ z : P3, z ≠ 0 ∧ Odd (Set.image (fun p => inner ℝ p z) T).ncard := by
  have hne : hfin.toFinset.Nonempty := ⟨hs.choose,hfin.mem_toFinset.mpr hs.choose_spec⟩
  have he : (hfin.toFinset.filter (fun p => inner ℝ p u ≠ a)).card ≤ 3 := by
    rw [←Set.ncard_coe_finset,coe_filter]
    simpa only [Set.Finite.mem_toFinset] using h
  obtain ⟨z,hz,ho⟩ := outside_three hne hu he
  rw [←Set.ncard_coe_finset,coe_image,hfin.coe_toFinset] at ho
  exact ⟨z,hz,ho⟩

#print axioms outside_three
#print axioms small
#print axioms two_planes_set
#print axioms exceptions_set
end PlanePair
end
end OddProjectionResearch
