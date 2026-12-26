import CenterBase
namespace ClackyTLIR
open Finset SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The second maximization protects every tied vertex whose uncut
neighbors are leaves. Any busy crossing neighbor would become a new
center by flipping this vertex, and no old center would be lost. -/
theorem max_cut_private (H : SimpleGraph V) [DecidableRel H.Adj] (hd : ∀ v, H.degree v ≤ 4) :
    ∃ p : V → Bool, (∀ p', (cutPairs H p').card ≤ (cutPairs H p).card) ∧
      ∀ u, (sameNeighbors H p u).card = (cutNeighbors H p u).card →
      (∀ v ∈ sameNeighbors H p u, (sameNeighbors H p v).card ≤ 1) →
      ∀ z ∈ cutNeighbors H p u, (sameNeighbors H p z).card = 0 := by
  classical
  obtain ⟨p0,_,hm0⟩ := exists_max_image (univ : Finset (V→Bool))
    (fun p => (cutPairs H p).card) (by simp)
  let cand := (univ : Finset (V→Bool)).filter (fun p => (cutPairs H p).card=(cutPairs H p0).card)
  let centers (p : V→Bool) := univ.filter (fun v => 2 ≤ (sameNeighbors H p v).card)
  obtain ⟨p,hp,hopt⟩ := exists_max_image cand (fun p => (centers p).card)
    ⟨p0,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hmax (p' : V→Bool) : (cutPairs H p').card ≤ (cutPairs H p).card :=
    (hm0 p' (mem_univ _)).trans_eq (mem_filter.mp hp).2.symm
  refine ⟨p,hmax,?_⟩
  intro u ht he z hz
  by_contra hn
  let q := Function.update p u (!p u)
  have splitu := sameCutDegree H p u
  have hq : (cutPairs H q).card=(cutPairs H p).card := by
    dsimp [q]
    rw [cutPairsDecompose _ _ u,cutPairsDecompose _ _ u,cutFlipAway,cutFlipCard];omega
  have hqopt := hopt q (mem_filter.mpr ⟨mem_univ _,hq.trans (mem_filter.mp hp).2⟩)
  have hflip (v : V) (hv : v ∈ cutNeighbors H p u) :
      (sameNeighbors H q v).card=(sameNeighbors H p v).card+1 := by
    have ha := (H.mem_neighborFinset _ _).mp (mem_filter.mp hv).1
    have hne := (mem_filter.mp hv).2
    have hmem : u ∈ cutNeighbors H p v :=
      mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr ha.symm,hne.symm⟩
    have hqv := sameCutDegree H q v
    have h1 := sameCutDegree H p v
    have hpos := card_pos.mpr (show (cutNeighbors H p v).Nonempty from ⟨u,hmem⟩)
    dsimp [q] at hqv ⊢
    rw [crossingFlipOther H p u v ha hne,card_erase_of_mem hmem] at hqv
    omega
  have sub : centers p ⊆ centers q := by
    intro w hw
    have hs : 2 ≤ (sameNeighbors H p w).card := (mem_filter.mp hw).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have hpw := sameCutDegree H p w
    have hqw := sameCutDegree H q w
    by_cases hwu : w=u
    · subst w
      dsimp [q] at hqw ⊢
      rw [cutFlipCard] at hqw;omega
    by_cases ha : H.Adj u w
    · by_cases hw' : p u=p w
      · have h := he w (mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr ha,hw'⟩)
        omega
      · rw [hflip w (mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr ha,hw'⟩)]
        omega
    · have h := congrArg Finset.card (nonNeighborFlipOther H p u w hwu ha)
      change (cutNeighbors H q w).card=(cutNeighbors H p w).card at h
      omega
  have hzwa := (H.mem_neighborFinset _ _).mp (mem_filter.mp hz).1
  have hzw := crossingMaxCutExcess H p hmax u z hzwa (mem_filter.mp hz).2
  have hzp := sameCutDegree H p z
  have hz' : (sameNeighbors H p z).card=1 := by have := hd z;omega
  have hzq : z ∈ centers q :=
    mem_filter.mpr ⟨mem_univ _,by rw [hflip z hz,hz']⟩
  have heq : centers p = centers q := eq_of_subset_of_card_le sub hqopt
  rw [←heq] at hzq
  have hzz : 2 ≤ (sameNeighbors H p z).card := (mem_filter.mp hzq).2
  omega

#print axioms max_cut_private
end
end ClackyTLIR
