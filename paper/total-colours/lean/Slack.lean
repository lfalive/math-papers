import Plan
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000

open Stars

def stable (d q b r x y : ℕ) : Prop :=
  blue (b+y-r) q = blue (b+x-r) q ∧ red d (b+y-r) q = red d (b+x-r) q

/-- A marked leaf can add either zero or one on its reserved edge,
since its target lies strictly between the two extremes. -/
lemma slack (d q b r o k x j : ℕ) (h0 : b+o ≤ d) (h1 : r ≤ b) (h2 : x ≤ o)
    (hj0 : 1 ≤ k → j ≤ 1) (ho : j ≤ o) (ht : 1 ≤ k → j = 1 → 1 ≤ x ∧ x < o) :
    ∃ l, l+j ≤ o ∧ (1 ≤ k → ∀ y, l ≤ y → y ≤ l+j → stable d q b r x y) := by
  by_cases hk : 1 ≤ k
  · have hj := hj0 hk
    by_cases hj' : j = 1
    · obtain ⟨hpos,hu⟩ := ht hk hj'
      by_cases hb : scoreParityBit (b+x-r) q = 0
      · refine ⟨x-1,by omega,?_⟩
        intro _ y hy hy'
        unfold stable blue red scoreParityBit
        unfold scoreParityBit at hb
        constructor <;> omega
      refine ⟨x,by omega,?_⟩
      intro _ y hy hy'
      unfold stable blue red scoreParityBit
      unfold scoreParityBit at hb
      constructor <;> omega
    refine ⟨x,by omega,?_⟩
    intro _ y hy hy'
    rw [show y=x by omega]
    exact ⟨rfl,rfl⟩
  exact ⟨0,by omega,fun h => (hk h).elim⟩

variable {G : SimpleGraph V} {p : V → ℕ} {J : V → Finset V}

lemma solve_zero (hc : GoodCut G p) (hj : Reserve G p J) :
    ∃ (L : V → Finset V) (R : SimpleGraph V) (l : V → ℕ), Plan G p L ∧ R ≤ parityBad G p ∧
      (∀ v, l v + (L v).card ≤ dg (parityOptionalHost G p) v) ∧
      ∀ y, (∀ v, p v = 0 → l v ≤ y v ∧ y v ≤ l v + (L v).card) →
        ∀ v w, (parityBad G p).Adj v w → p v = 0 → goodScore G p R y v w := by
  classical
  obtain ⟨a,ha⟩ := reserve_initial hc hj
  obtain ⟨R,t,hR,ht,ht',hs⟩ := virtual_counts hc ha
  let B := parityBlueBase G p
  let K := parityBad G p
  let O := parityOptionalHost G p
  let q := blueParity G p
  let X (v : V) := a v + t v
  have hX : Live G p R X := by
    refine ⟨?_,?_⟩
    · intro v
      by_cases h : 2 ≤ dg K v
      · dsimp only [X]
        rw [ha.center v h,zero_add]
        exact (ht v).trans (hc.half v)
      dsimp only [X]
      rw [ht' v (show dg K v ≤ 1 by omega),add_zero]
      exact ha.small v
    intro v w h
    simp only [goodScore,X]
    simpa only [add_assoc] using hs v w h
  obtain ⟨x,hx,hsame,hact⟩ := activate hc hR hX
  obtain ⟨L,hL,hinter⟩ := extend_plan hc hj hact (by
    intro v hk hn
    have he := marked_leaf hc hj hn
    rw [hsame v he]
    dsimp only [X]
    rw [ht' v he,add_zero]
    exact ha.inside v hk hn)
  have hl (v : V) : ∃ l, l + (L v).card ≤ dg O v ∧
      (1 ≤ dg K v → ∀ y, l ≤ y → y ≤ l+(L v).card →
        stable (dg G v) (q v) (dg B v) (dg R v) (x v) y) := by
    refine slack _ _ _ _ _ _ _ _ (count_room G p v) (DengQiu.dg_mono (hR.trans (contains G p)) v) (hx.1 v) (hL.one v) ?_ ?_
    · rw [dg_eq,←card_neighborFinset_eq_degree]
      exact card_le_card fun w h => (O.mem_neighborFinset _ _).mpr (hL.valid v w h).2
    intro hv hh
    exact hinter v hv (card_pos.mp (by omega))
  choose l hle he using hl
  refine ⟨L,R,l,hL,hR,hle,?_⟩
  intro y hy v w hw hv
  have hw' : p w = 0 := hw.2.1.symm.trans hv
  have h1 := he v (dg_pos_of_adj hw) _ (hy v hv).1 (hy v hv).2
  have h2 := he w (dg_pos_of_adj hw.symm) _ (hy w hw').1 (hy w hw').2
  have h3 := hx.2 v w hw
  unfold goodScore at h3 ⊢
  unfold ok at h3 ⊢
  dsimp only [stable,q,B] at h1 h2
  simp only [h1.1,h1.2,h2.1,h2.2]
  exact h3

#print axioms slack
#print axioms solve_zero
end
end ClackyTLIR.Split
