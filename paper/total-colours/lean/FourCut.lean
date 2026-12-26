import PrivateCut
namespace ClackyTLIR
open SimpleGraph Finset
noncomputable section
variable {V : Type*} [Fintype V]

/-- Every vertex of degree four has at most one neighbor of degree
four, with degrees measured in the same-parity graph. -/
def FourMatching (H : SimpleGraph V) : Prop :=
  ∀ v w z, H.Adj v w → H.Adj v z → dg H v=4 → dg H w=4 → dg H z=4 → w=z

theorem fourMatchingCut (G : SimpleGraph V) (hd : ∀ v, dg (paritySameGraph G) v ≤ 4)
    (hind : FourMatching (paritySameGraph G)) :
    ∃ p : V → ℕ, ReservoirCut G p := by
  classical
  let H := paritySameGraph G
  have hdeg (v : V) : H.degree v ≤ 4 := by rw [←dg_eq];exact hd v
  obtain ⟨q,hmax,hcl⟩ := max_cut_private H hdeg
  let p (v : V) := if q v then 1 else 0
  have hp (v w : V) : p v = p w ↔ q v = q w := by
    cases h1 : q v <;> cases h2 : q w <;> simp [p,h1,h2]
  let K := parityBad G p
  let O := parityOptionalHost G p
  have hK (v : V) : dg K v = (sameNeighbors H q v).card := by
    rw [dg_eq,←card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp only [sameNeighbors,mem_filter,mem_neighborFinset]
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
    rw [hp]
    tauto
  have hO (v : V) : dg O v = (cutNeighbors H q v).card := by
    have h1 := parity_partition G p v
    change dg H v = dg K v + dg O v at h1
    rw [dg_eq H,hK v] at h1
    have h2 := sameCutDegree H q v
    omega
  have half (v : V) : dg K v ≤ dg O v := by
    rw [hK,hO]
    have h1 := sameCutDegree H q v
    have h2 := localHalfOfMaximumCut H q hmax v
    omega
  have split (v : V) : dg K v + dg O v = dg H v := (parity_partition G p v).symm
  have top (v : V) (hv : 2 ≤ dg K v) : dg H v = 4 := by
    have h1 := half v
    have h2 := split v
    have h3 : dg H v ≤ 4 := hd v
    omega
  refine ⟨p,fun v => by dsimp [p];split <;> omega,?_,fun v _ => half v,?_⟩
  · intro v w h hv
    have ha : H.Adj v w := ⟨h.1,h.2.2⟩
    have hn := fun he => h.2.1 ((hp v w).mpr he)
    change 2 ≤ dg K v at hv
    change dg K w = 0
    by_contra h0
    have he := crossingMaxCutExcess H q hmax v w ha hn
    rw [←hO,←hO,←dg_eq,←dg_eq] at he
    have h1 := split v
    have h2 := split w
    have h3 := top v hv
    have hw : dg H w = 4 := by have h4 : dg H w ≤ 4 := hd w;omega
    have ht : (sameNeighbors H q v).card=(cutNeighbors H q v).card := by
      rw [←hK,←hO]; have := half v;omega
    have leaf (z : V) (hz : z ∈ sameNeighbors H q v) : (sameNeighbors H q z).card ≤ 1 := by
      have haz := (H.mem_neighborFinset _ _).mp (mem_filter.mp hz).1
      rw [←hK]
      by_contra! hge
      have heq := hind v w z ha haz h3 hw (top z hge)
      exact hn (heq.symm ▸ (mem_filter.mp hz).2)
    have hc := hcl v ht leaf w (mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr ha,hn⟩)
    exact h0 ((hK w).trans hc)
  · intro v w h hv hw
    change K.Adj v w at h
    change dg K v ≤ 1 at hv
    change dg K w ≤ 1 at hw
    by_cases hbig : 3 ≤ dg O v + dg O w
    · exact Or.inl hbig
    right
    have hv1 := dg_pos_of_adj h
    have hw1 := dg_pos_of_adj h.symm
    have hdeg' : H.degree v = 2 := by
      rw [←dg_eq]
      have h1 := half v
      have h2 := half w
      have h3 := split v
      omega
    have hv' : (sameNeighbors H q v).card = 1 := by rw [←hK];omega
    have ht : (sameNeighbors H q v).card=(cutNeighbors H q v).card := by
      have := sameCutDegree H q v
      omega
    have he (z : V) (hz : z ∈ sameNeighbors H q v) : (sameNeighbors H q z).card ≤ 1 := by
      have hw' : w ∈ sameNeighbors H q v :=
        mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr ⟨h.1,h.2.2⟩,(hp _ _).mp h.2.1⟩
      have hzw := card_le_one.mp hv'.le z hz w hw'
      rw [hzw,←hK];exact hw
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (cutNeighbors H q v).card by omega)
    have hz' := (H.mem_neighborFinset _ _).mp (mem_filter.mp hz).1
    have hclean := hcl v ht he z hz
    exact ⟨z,⟨hz'.1,fun e => (mem_filter.mp hz).2 ((hp _ _).mp e),hz'.2⟩,(hK z).trans hclean⟩

#print axioms fourMatchingCut
end
end ClackyTLIR
