import Scarce
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000

def free (K O : SimpleGraph V) (v : V) := dg K v < dg O v
def options (K O : SimpleGraph V) (u : V) :=
  (O.neighborFinset u).filter (free K O)

def scant (K O : SimpleGraph V) (p : V → ℕ) (u w : V) :=
  p u = 1 ∧ 1 ≤ dg K u ∧ (options K O u).card = 1 ∧ O.Adj u w ∧ free K O w

structure Ring3 (K O : SimpleGraph V) (u a b c : V) : Prop where
  ab : K.Adj a b
  ac : K.Adj a c
  bc : K.Adj b c
  ua : O.Adj u a
  ub : O.Adj u b
  uc : O.Adj u c

structure GoodCut (G : SimpleGraph V) (p : V → ℕ) : Prop where
  bits : ∀ v, p v ≤ 1
  four : ∀ v, dg (parityBad G p) v + dg (parityOptionalHost G p) v ≤ 4
  half : ∀ v, dg (parityBad G p) v ≤ dg (parityOptionalHost G p) v
  strict : ∀ v, p v=1 → dg (parityBad G p) v < dg (parityOptionalHost G p) v
  small : ∀ v, p v = 1 → dg (parityBad G p) v ≤ 1
  rare : ∀ u w, scant (parityBad G p) (parityOptionalHost G p) p u w →
    1 ≤ dg (parityBad G p) w → dg (parityOptionalHost G p) w = 3 ∧
    ∀ v, scant (parityBad G p) (parityOptionalHost G p) p v w → u=v ∨ ((parityBad G p).Adj u v ∧ TwinFans (paritySameGraph G) u v w)
  ring : ∀ u, p u = 1 → 1 ≤ dg (parityBad G p) u →
    (options (parityBad G p) (parityOptionalHost G p) u).card = 0 →
    ∃ a b c, Ring3 (parityBad G p) (parityOptionalHost G p) u a b c
  shared : ∀ u v w, p u=1 → p v=1 → 1 ≤ dg (parityBad G p) u → 1 ≤ dg (parityBad G p) v →
    (parityOptionalHost G p).Adj u w → (parityOptionalHost G p).Adj v w →
    2 ≤ dg (parityBad G p) w → u=v ∨ (parityBad G p).Adj u v

theorem fixed_cut (G : SimpleGraph V) (hd : ∀ v, dg (paritySameGraph G) v ≤ 4)
    (q : V → Bool) (hmax : Best (paritySameGraph G) q) (hmin : Cheap (paritySameGraph G) q) :
    GoodCut G (fun v => if q v then 1 else 0) := by
  classical
  let H := paritySameGraph G
  change Best H q at hmax
  change Cheap H q at hmin
  have hless := strict_side hmax hmin
  let p (v : V) := if q v then 1 else 0
  change GoodCut G p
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
  have four (v : V) : dg K v + dg O v ≤ 4 := by
    rw [← parity_partition G p]; exact hd v
  have strict (v : V) (hv : p v = 1) : dg K v < dg O v := by
    rw [hK,hO]
    exact hless v (by simpa [p] using hv)
  have th {u w : V} (hu : p u = 1) (hk : 1 ≤ dg K u) (hw : O.Adj u w)
      (hy : ¬free K O w) : Fit H q u ∧ Touch H q u w := by
    have ha : H.Adj u w := ⟨hw.1,hw.2.2⟩
    have hc : q u ≠ q w := fun h => hw.2.1 ((hp _ _).mpr h)
    have ht0 : q u=true := by simpa [p] using hu
    have ht1 : q w=false := by cases he : q w; rfl; exact (hc (ht0.trans he.symm)).elim
    have he : (sameNeighbors H q w).card = (cutNeighbors H q w).card := by
      rw [←hK,←hO];unfold free at hy;have := half w;omega
    obtain ⟨h1,h2⟩ := neighbor_four hmax hmin hd ht0 (by rw [←hK];exact hk) ha hc he
    rw [dg_eq] at h1 h2
    have hh := hless u ht0
    have h3 := sameCutDegree H q u
    have h4 := sameCutDegree H q w
    rw [hK] at hk
    exact ⟨⟨h1,by omega⟩,ha,ht1,h2,by omega⟩
  let bad (u : V) := (O.neighborFinset u).filter fun w => ¬free K O w
  have size (u : V) : (options K O u).card + (bad u).card = dg O u := by
    rw [dg_eq,←card_neighborFinset_eq_degree]
    exact card_filter_add_card_filter_not _
  have bh {u w : V} (hu : p u=1) (hk : 1 ≤ dg K u) (hw : w ∈ bad u) :
      Fit H q u ∧ Touch H q u w := th hu hk
    ((O.mem_neighborFinset _ _).mp (mem_filter.mp hw).1) (mem_filter.mp hw).2
  have bs {u : V} (hu : p u=1) (hk : 1 ≤ dg K u) (hs : (options K O u).card ≤ 1) :
      (options K O u).card + (bad u).card = 3 := by
    have h := strict u hu
    have he := size u
    have hn : (bad u).Nonempty := card_pos.mp (by omega)
    obtain ⟨x,hx⟩ := hn
    rw [he,hO]
    exact (bh hu hk hx).1.2
  have sh {u w : V} (h : scant K O p u w) : Short H q u w := by
    obtain ⟨hu,hk,hs,ha,hf⟩ := h
    have he := bs hu hk (by omega)
    obtain ⟨a,ha',b,hb',hne⟩ := one_lt_card.mp (show 1 < (bad u).card by omega)
    have hh : q u=true := by simpa [p] using hu
    have hz : q w=false := by
      cases hw : q w
      · rfl
      exact (ha.2.1 ((hp _ _).mpr (hh.trans hw.symm))).elim
    exact ⟨⟨ha.1,ha.2.2⟩,(bh hu hk ha').1,hh,hz,a,b,(bh hu hk ha').2,(bh hu hk hb').2,hne,
      fun e => (mem_filter.mp ha').2 (e.symm ▸ hf),fun e => (mem_filter.mp hb').2 (e.symm ▸ hf)⟩
  refine ⟨fun v => by dsimp [p];split <;> omega,four,half,strict,?_,?_,?_,?_⟩
  · intro v hv
    change dg K v ≤ 1
    have := strict v hv;have := four v;omega
  · intro u w h hw
    change scant K O p u w at h
    change 1 ≤ dg K w at hw
    have hi : (sameNeighbors H q w).card=1 := by
      have hh : dg K w < dg O w := h.2.2.2.2
      rw [← hK];have := four w;omega
    have hw' : H.degree w ≤ 4 := by rw [←dg_eq];exact hd _
    refine ⟨?_,?_⟩
    · change dg O w = 3
      rw [hO];exact (short_fit hmax hmin (sh h) hi hw').2
    intro v hv
    rcases short_pair hmax hmin (sh h) (sh hv) hi hw' with h'|⟨ha,ht⟩
    · exact .inl h'
    exact .inr ⟨⟨ha.1,h.1.trans hv.1.symm,ha.2⟩,ht⟩
  · intro u hu hk hs
    change (options K O u).card=0 at hs
    have he := bs hu hk (by omega)
    obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp (show 1 < (bad u).card by omega)
    obtain ⟨c,hc,hc'⟩ := exists_mem_notMem_of_card_lt_card
      (show ({a,b} : Finset V).card < (bad u).card by simp [hne];omega)
    simp only [mem_insert,mem_singleton,not_or] at hc'
    have hadj {i j : V} (hi : i ∈ bad u) (hj : j ∈ bad u) (hn : i ≠ j) : K.Adj i j := by
      have h1 := bh hu hk hi
      have h2 := bh hu hk hj
      have h := touch_pair hmax h1.1 (by simpa [p] using hu) h1.2 h2.2 hn
      exact ⟨h.1,(hp i j).mpr (h1.2.2.1.trans h2.2.2.1.symm),h.2⟩
    have ho {i : V} (hi : i ∈ bad u) := (O.mem_neighborFinset _ _).mp (mem_filter.mp hi).1
    exact ⟨a,b,c,hadj ha hb hne,hadj ha hc (Ne.symm hc'.1),hadj hb hc (Ne.symm hc'.2),ho ha,ho hb,ho hc⟩
  intro u v w hu hv hk hk' h1 h2 he
  have hw : ¬free K O w := by
    change 2 ≤ dg K w at he
    unfold free;have := four w;omega
  obtain ⟨hf,ht'⟩ := th hu hk h1 hw
  by_cases h : u=v
  · exact Or.inl h
  right
  by_cases ha : H.Adj u v
  · exact ⟨ha.1,hu.trans hv.symm,ha.2⟩
  exact (noncompeting hmax hmin hf (by simpa [p] using hu) ht' (by simpa [p] using hv)
    (by rw [←hK];exact hk') (by rw [←dg_eq];exact hd v) (Ne.symm h) ha (show H.Adj w v from
      ⟨h2.1.symm,h2.2.2.symm⟩)).elim

theorem good_cut (G : SimpleGraph V) (hd : ∀ v, dg (paritySameGraph G) v ≤ 4) :
    ∃ p : V → ℕ, GoodCut G p := by
  obtain ⟨q,hmax,hmin⟩ := weighted (paritySameGraph G)
  exact ⟨_,fixed_cut G hd q hmax hmin⟩

#print axioms fixed_cut
#print axioms good_cut
end
end ClackyTLIR.Split
