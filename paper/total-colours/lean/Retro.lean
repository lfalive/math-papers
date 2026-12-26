import Point
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000

variable {G : SimpleGraph V} {p : V → ℕ}
local notation "K" => parityBad G p
local notation "O" => parityOptionalHost G p
local notation "H" => paritySameGraph G
variable {P W Q : Finset V} {u v w x y z : V}

/-- A deleted pair which can reproduce the zero excess of w. -/
def trigger (G : SimpleGraph V) (p : V → ℕ) (P W Q : Finset V) (w x : V) :=
  p x=0 ∧ x ∉ hidden (parityOptionalHost G p) p P ∧
  x ∈ hidden (parityOptionalHost G p) p Q ∧
  toll (parityBad G p) (hidden (parityOptionalHost G p) p P) W x ≤ 1 ∧
  delta (parityBad G p) (parityOptionalHost G p) W x=0 ∧
  ∃ i ∈ P, i ∉ Q ∧ (parityOptionalHost G p).Adj i w ∧ (parityOptionalHost G p).Adj i x ∧
  ∃ j, (parityBad G p).Adj i j ∧ j ∉ Q

/-- Upon reversing a forced allocation, at most three of its four inputs
can be blocked. The restored input uses at most the one unit just freed. -/
theorem bill_step (hs : StateCut G p P W) (hc : GoodCut G p)
    (hq : Q ⊆ P) (hw0 : p w=0) (hn : w ∉ W) (hw : delta K O W w ≤ 2)
    (htr : claimsAt O Q w → ∃ T : Finset V, T.card=4 ∧ ∀ x ∈ T, trigger G p P W Q w x) :
    Bill K O p Q (insert w W) := by
  classical
  intro s ha hv ht
  let D := hidden O p P
  let E := hidden O p Q
  have de : D ⊆ E := hidden_sub O p hq
  have h1 : ∀ i ∈ s, p i=1 → i ∈ P := fun i h hp => hq (ha i h hp)
  have h2 : ∀ i ∈ s, i ∉ D := fun i h h' => hv i h (de h')
  by_cases hws : w ∈ s
  case neg =>
    have eq : loss K O (insert w W) s = loss K O W s := by
      unfold loss
      congr 1
      apply sum_congr rfl
      intro i hi
      have hne : i ≠ w := fun h => hws (h ▸ hi)
      simp [delta,hne]
    rw [eq]
    apply hs.test _ h1 h2
    apply le_trans _ ht
    apply sum_le_sum
    intro i hi
    have hne : i ≠ w := fun h => hws (h ▸ hi)
    simp only [toll,mem_insert,hne,false_or]
    exact Nat.add_le_add (card_le_card (inter_subset_inter (Subset.refl _) de)) le_rfl
  have hclaim : claimsAt O Q w := by
    by_contra he
    exact hv _ hws (mem_filter.mpr ⟨mem_univ _,hw0,he⟩)
  obtain ⟨T,h4,hspec⟩ := htr hclaim
  have hb := (toll_down K W de hws hn).trans ht
  have hfree : T ⊆ E := fun i h => (hspec i h).2.2.1
  let Cut (i : V) := (K).neighborFinset i ∩ E
  have hblocked : (s.biUnion Cut).card < T.card := by
    have hi : (s.biUnion Cut).card ≤ ∑ i ∈ s, (Cut i).card := card_biUnion_le
    have hlt : 1 ≤ ∑ i ∈ s, if i ∈ insert w W then 1 else (0:ℕ) := by
      rw [←sum_filter]
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact card_pos.mpr ⟨_,mem_filter.mpr ⟨hws,mem_insert_self _ _⟩⟩
    change (∑ i ∈ s, ((Cut i).card + if i ∈ insert w W then 1 else 0)) ≤ 4 at ht
    rw [sum_add_distrib] at ht
    omega
  obtain ⟨x,hx,havoid⟩ := exists_mem_notMem_of_card_lt_card hblocked
  have hnx : ∀ z ∈ s, ¬(K).Adj x z := by
    intro z hz he
    exact havoid (mem_biUnion.mpr ⟨z,hz,mem_inter.mpr ⟨((K).mem_neighborFinset _ _).mpr he.symm,hfree hx⟩⟩)
  obtain ⟨hx0,hxd,hxe,hxt,hxc,i,hip,hiq,hiw,hix,j,hij,hjq⟩ := hspec x hx
  have hxs : x ∉ s := fun hh => hv _ hh hxe
  have hxw : x ≠ w := fun h => hxs (h.symm ▸ hws)
  have his : i ∉ insert x s := by
    intro h
    rcases mem_insert.mp h with h|h
    · exact hix.ne h
    exact hiq (ha i h (hs.one hip))
  have hz : 0 ≤ loss K O W (insert i (insert x s)) := by
    apply hs.test
    · intro z hm hz
      rcases mem_insert.mp hm with rfl|hm
      · exact hip
      rcases mem_insert.mp hm with rfl|hm
      · omega
      exact h1 _ hm hz
    · intro z hm
      rcases mem_insert.mp hm with rfl|hm
      · exact active_visible O P (hs.one hip)
      rcases mem_insert.mp hm with rfl|hm
      · exact hxd
      exact h2 _ hm
    rw [sum_insert his,sum_insert hxs,hs.toll_zero hip]
    unfold D at hb
    omega
  have hxadd := loss_bound W hxs hnx (empty_subset s) (show ∀ i ∈ (∅ : Finset V), (O).Adj x i by simp)
  have hni : ∀ z ∈ insert x s, ¬(K).Adj i z := by
    intro z h
    rcases mem_insert.mp h with rfl|h
    · exact fun e => hix.2.1 e.2.1
    exact hs.forbid hip hij (hc.small i (hs.one hip)) ha hjq _ h
  have hsub : ({x,w} : Finset V) ⊆ insert x s := by simp [hws]
  have hiadd := loss_bound W his hni hsub (show ∀ i' ∈ ({x,w} : Finset V), (O).Adj i i' by
    intro z h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact hix
    exact hiw)
  rw [show ({x,w} : Finset V).card=2 by simp [hxw]] at hiadd
  rw [card_empty] at hxadd
  rw [loss_charge hws hn]
  have := hs.pay hc hip
  omega

#print axioms bill_step
end
end ClackyTLIR.Split
