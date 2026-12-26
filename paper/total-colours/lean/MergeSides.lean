import Realize
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000

open Stars
variable {G : SimpleGraph V} {p : V → ℕ}

theorem merge (hc : GoodCut G p) {J : V → Finset V} (hj : Reserve G p J) :
    ∃ Y R : SimpleGraph V, Y ≤ parityOptionalHost G p ∧ R ≤ parityBad G p ∧
      ∀ v w, (parityBad G p).Adj v w → goodScore G p R (dg Y) v w := by
  classical
  obtain ⟨L,Z,l,hL,hZ,hl,h0⟩ := solve_zero hc hj
  obtain ⟨Y,hY,hy,h1⟩ := realize hc hL l hl
  let K := parityBad G p
  let B := parityBlueBase G p
  let q := blueParity G p
  let x (v : V) := dg B v + dg Y v
  let F (v : V) := blue (x v) (q v)
  let R : SimpleGraph V :=
    { Adj := fun v w => K.Adj v w ∧ if p v=0 then Z.Adj v w else F v=F w
      symm := ⟨fun v w h => by
        refine ⟨h.1.symm,?_⟩
        have hh := h.2
        rw [←h.1.2.1]
        by_cases hv : p v=0
        · rw [ite_eq_left hv] at hh ⊢; exact hh.symm
        rw [ite_eq_right hv] at hh ⊢; exact hh.symm⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hR : R ≤ K := fun _ _ h => h.1
  have zero (v w) (hv : p v=0) : R.Adj v w ↔ Z.Adj v w := by
    change (K.Adj v w ∧ (if p v=0 then Z.Adj v w else F v=F w)) ↔ _
    rw [ite_eq_left hv]
    exact ⟨fun h => h.2,fun h => ⟨hZ h,h⟩⟩
  have zero_count (v) (hv : p v=0) : dg R v = dg Z v := by
    have he : R.neighborFinset v = Z.neighborFinset v := by
      ext w; rw [mem_neighborFinset,mem_neighborFinset,zero _ _ hv]
    rw [dg_eq,dg_eq Z,←card_neighborFinset_eq_degree,←card_neighborFinset_eq_degree,he]
  have one (v w) (hv : p v=1) (h : K.Adj v w) : R.Adj v w ↔ F v=F w := by
    change (K.Adj v w ∧ (if p v=0 then Z.Adj v w else F v=F w)) ↔ _
    simp [h,hv]
  have one_count (v w) (hv : p v=1) (h : K.Adj v w) :
      dg R v = if F v=F w then 1 else 0 := by
    have hm := hc.small v hv
    have ht := (DengQiu.dg_mono hR v).trans hm
    by_cases he : F v=F w
    · have := dg_pos_of_adj ((one v w hv h).mpr he)
      rw [ite_eq_left he];omega
    rw [ite_eq_right he,dg_eq,←card_neighborFinset_eq_degree,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro i hi
    have hh := (R.mem_neighborFinset _ _).mp hi
    have hiw := sole hm (hR hh) h
    subst i
    exact he ((one _ _ hv h).mp hh)
  have upper (v : V) : x v ≤ dg G v :=
    (Nat.add_le_add_left (DengQiu.dg_mono hY v) _).trans (count_room G p v)
  have lower (v w) (he : K.Adj v w) : 1 ≤ x v :=
    (dg_pos_of_adj (contains G p he)).trans (Nat.le_add_right _ _)
  refine ⟨Y,R,hY,hR,?_⟩
  intro v w he
  by_cases hv : p v=0
  · have hw := he.2.1.symm.trans hv
    have hh := h0 (dg Y) hy v w he hv
    simp only [goodScore,ok] at hh ⊢
    rw [zero_count _ hv,zero_count _ hw]
    by_cases hz : Z.Adj v w
    · rw [ite_eq_left ((zero _ _ hv).mpr hz)]
      rwa [ite_eq_left hz] at hh
    rw [ite_eq_right (mt (zero _ _ hv).mp hz)]
    rwa [ite_eq_right hz] at hh
  have hv' : p v=1 := by have := hc.bits v;omega
  have hw := he.2.1.symm.trans hv'
  have hq : q v = q w := by
    have hp := he.2.1
    have hd := he.2.2
    unfold q blueParity
    omega
  simp only [goodScore,ok]
  rw [one_count _ _ hv' he,one_count _ _ hw he.symm]
  by_cases hh : F v = F w
  · rw [ite_eq_left ((one v w hv' he).mpr hh),ite_eq_left hh,ite_eq_left hh.symm]
    intro hr
    change red (dg G v) (x v-1) (q v) = red (dg G w) (x w-1) (q w) at hr
    unfold F at hh
    rw [←hq] at hh hr
    have ho := rawPairObstruction _ _ (x v) (x w) (q v) (lower v w he)
      (lower w v he.symm) (upper v) (upper w) he.2.2 hh hr
    have hs := h1 v w he hv'
    rcases ho with h|h|h
    · exact hs.1 h.1 h.2
    · exact hs.2.1 h.1 h.2
    exact hs.2.2 h.1 h.2
  rw [ite_eq_right (mt (one v w hv' he).mp hh),ite_eq_right hh,ite_eq_right (Ne.symm hh)]
  exact hh

theorem reserved_two (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℕ)
    (hc : GoodCut G p) {J : V → Finset V} (hj : Reserve G p J) : TwoTotal G := by
  classical
  obtain ⟨Y,R,hY,hR,hs⟩ := merge hc hj
  let K := parityBad G p
  let A := parityBlueBase G p
  let B := (A ⊔ Y) \ R
  have hsub : R ≤ A ⊔ Y := fun _ _ h => Or.inl (contains G p (hR h))
  have hdeg (v : V) : dg B v = dg A v + dg Y v - dg R v := by
    unfold B
    rw [dg_sdiff _ _ hsub,dg_union_add (H:=A) (J:=Y) (fun _ _ h h' => (hY h').2.1 h.2)]
  have hbg : B ≤ G := fun _ _ h =>
    (show A ⊔ Y ≤ G from sup_le (fun _ _ h => h.1) (fun _ _ h => (hY h).1)) h.1
  apply parityTwoTotalWithResidual G p hc.bits B hbg
  · intro v w h hq
    have hk : K.Adj v w := by
      rcases h.1 with h'|h'
      · exact ⟨h'.1,h'.2,blueParity_eq_degreeParity G p v w h'.2 hq⟩
      exact False.elim (blueParity_ne_cross G p hc.bits v w (hY h').2.1 (hY h').2.2 hq)
    have hh := hs v w hk
    unfold goodScore ok at hh
    rw [ite_eq_right h.2] at hh
    rw [hdeg,hdeg]
    exact hh
  intro v w h hn he
  have hr : R.Adj v w := by
    by_contra h'
    exact hn ⟨Or.inl ⟨h,he⟩,h'⟩
  have hh := hs v w (hR hr)
  unfold goodScore ok at hh
  rw [ite_eq_left hr] at hh
  rw [hdeg,hdeg]
  exact hh

theorem good_two (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℕ)
    (hc : GoodCut G p) {c : V → V} (hc' : ColourBlocks (paritySameGraph G) c)
    (ht : ByBlock (paritySameGraph G) c) : TwoTotal G := by
  obtain ⟨J,hj⟩ := allocate hc hc' ht
  exact reserved_two G p hc hj

#print axioms reserved_two
#print axioms merge
#print axioms good_two
end
end ClackyTLIR.Split
