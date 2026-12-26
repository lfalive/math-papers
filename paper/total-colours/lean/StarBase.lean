import RawBase
-- MultiParentLocked.lean
namespace ClackyTLIR
open Finset SimpleGraph
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000

private theorem locked_sum_match_card_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (C : Finset ℕ)
    (v : ι→ℕ) (f : ℕ→ℕ) (hf : Set.InjOn f (C : Set ℕ)) :
    (∑ j∈C,(S.filter (fun i=>v i=f j)).card)≤S.card := by
  have hdis : (C:Set ℕ).PairwiseDisjoint (fun j=>S.filter (fun i=>v i=f j)) := by
    intro x hx y hy hne
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact hne (hf hx hy ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))
  rw [←card_biUnion hdis]
  apply card_le_card
  intro i hi
  obtain ⟨j,_,hj⟩:=mem_biUnion.mp hi
  exact (mem_filter.mp hj).1

/-- One can meet all earlier residual edges at once using at most one
optional addition per earlier edge. This is a finite score selection lemma,
not a global graph statement by itself. -/
theorem multiParentLockedChoice {ι:Type*} [DecidableEq ι] (S T:Finset ι)
    (d b q:ℕ) (blue red:ι→ℕ) (hb:S.card≤b) (hd:b+S.card+2*T.card≤d) (hq:q≤1) :
    ∃ (a:ℕ) (R:Finset ι), a≤S.card+2*T.card ∧ R⊆S ∧
      let x:=b+a-R.card
      let F:=x+scoreParityBit x q
      (∀ i∈S, if i∈R then d+1-F≠red i else F≠blue i) ∧ (∀ i∈T,F≠blue i) := by
  classical
  let m:=S.card
  let n:=T.card
  let M:=m+2*n
  let base:=b-m
  let delta:=scoreParityBit base q
  let F (j:ℕ):=base+delta+2*j
  let C:=range (m+n+1)
  let L (j:ℕ):=S.filter (fun i=>blue i=F j)
  let U (j:ℕ):=S.filter (fun i=>red i=d+1-F j)
  let W (j:ℕ):=T.filter (fun i=>blue i=F j)
  have hdelta:delta≤1:=scoreParityBit_le _ _
  have hbase:base+m=b:=by dsimp [base,m];omega
  have hfmax (j:ℕ)(hj:j∈C):F j≤d+1 := by
    have H:=mem_range.mp hj
    dsimp [F,C,m,n,M] at *;omega
  have hFinj : Set.InjOn F (C:Set ℕ) := by intro x _ y _ H;dsimp [F] at H;omega
  have hRinj : Set.InjOn (fun j=>d+1-F j) (C:Set ℕ) := by
    intro x hx y hy H
    have Hx:=hfmax x hx
    have Hy:=hfmax y hy
    change d+1-F x=d+1-F y at H
    exact hFinj hx hy (by omega)
  have hLsum : (∑ j∈C,(L j).card)≤ m:=locked_sum_match_card_le S C blue F hFinj
  have hUsum : (∑ j∈C,(U j).card)≤ m:=locked_sum_match_card_le S C red (fun j=>d+1-F j) hRinj
  have hWsum : (∑ j∈C,(W j).card)≤ n:=locked_sum_match_card_le T C blue F hFinj
  let special:=if delta=0 then 0 else m+n
  have hs:special∈C:=by dsimp [special,C];apply mem_range.mpr;split <;> omega
  have hchoose : ∃ j∈C,(L j).card+(U j).card+2*(W j).card≤1 ∧ (j=special→(L j).card+(U j).card+2*(W j).card=0) := by
    by_contra! H
    have Hlow : ∀ j∈C.erase special,2≤(L j).card+(U j).card+2*(W j).card := by
      intro j hj
      have H1:=mem_erase.mp hj
      by_contra! H2
      exact H1.1 (H j H1.2 (by omega)).1
    have Hpoint : 1≤(L special).card+(U special).card+2*(W special).card := by
      by_contra! H0
      exact (H special hs (by omega)).2 (by omega)
    have Hsum : 2*(C.erase special).card≤∑ j∈C.erase special, ((L j).card+(U j).card+2*(W j).card) := by
      calc 2*(C.erase special).card = ∑ _j∈C.erase special,(2:ℕ) := by simp [mul_comm]
           _ ≤ _ := sum_le_sum Hlow
    have HC:(C.erase special).card=m+n:=by rw [card_erase_of_mem hs];simp [C]
    have Htot : (∑ j∈C,((L j).card+(U j).card+2*(W j).card))≤2*(m+n) := by rw [sum_add_distrib,sum_add_distrib,←Finset.mul_sum];omega
    rw [←sum_erase_add C (fun j=>(L j).card+(U j).card+2*(W j).card) hs] at Htot
    omega
  obtain ⟨j,hj,hsmall,hsp⟩:=hchoose
  let z:=F j
  let l:= (L j).card
  let u:= (U j).card
  have hJ:j≤ m+n:=by have H:=mem_range.mp hj;omega
  have hZ:z≤b+M+1:=by dsimp [z,F,M];omega
  have hLo: b-z≤ m:=by dsimp [z,F,M];omega
  have hNo : Disjoint (L j) (U j) := by
    apply Finset.disjoint_left.mpr
    intro i hi hu
    have H1:=card_pos.mpr ⟨i,hi⟩
    have H2:=card_pos.mpr ⟨i,hu⟩
    omega
  have hl : l≤b+M+1-z := by
    by_cases H:j=special
    · have HH:=hsp H; dsimp [l,u] at *;omega
    · have Hpos:0<b+M+1-z:=by
        dsimp [z,F,special,M] at *
        split at H <;> omega
      dsimp [l,u] at *;omega
  have hu : u≤ m-(b-z) := by
    have hu0:u≤ m:=card_le_card (filter_subset _ _)
    by_cases hzero:m=0
    · omega
    by_cases H:j=special
    · have HH:=hsp H;dsimp [l,u] at *;omega
    · have Hpos:0 < m-(b-z):=by
        dsimp [z,F,special,M] at *
        split at H <;> omega
      dsimp [l,u] at *;omega
  have hLU : l+u≤ m := by
    have H := card_le_card (show L j∪U j⊆S from union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint hNo] at H
    exact H
  let rr:=max l (b-z)
  have hrr1:rr≤ m-u:=by dsimp [rr];omega
  have hrr2:rr≤b+M+1-z:=by dsimp [rr];omega
  have hLsub : L j⊆S\U j := by
    intro i hi
    exact mem_sdiff.mpr ⟨(mem_filter.mp hi).1,fun h=>Finset.disjoint_left.mp hNo hi h⟩
  have hUsub : U j⊆S := filter_subset _ _
  have hAvail:(S\U j).card=m-u:=card_sdiff_of_subset hUsub
  have hsubcard : rr≤(S\U j).card:=by rw [hAvail];exact hrr1
  have hLower : (L j).card≤rr:=le_max_left _ _
  obtain ⟨R,hLR,hRS,hRc⟩:=exists_subsuperset_card_eq hLsub hLower hsubcard
  have hRS' : R⊆S := hRS.trans sdiff_subset
  let A:=z+rr-b
  have hAR: z+rr≥b := by dsimp [rr];omega
  have hA : A≤M+1 := by dsimp [A];omega
  have hzParity : z%2=q := by
    have HH:=scoreParityBit_correct base q hq
    dsimp [z,F,delta];omega
  let a:=min M A
  have ha:a≤M:=min_le_left _ _
  have hscore : (b+a-R.card)+scoreParityBit (b+a-R.card) q=z := by
    rw [hRc]
    by_cases H:A≤M
    · have Ha:a=A:=min_eq_right H
      have Hx:b+a-rr=z:=by dsimp [A] at *;omega
      rw [Hx];unfold scoreParityBit;omega
    · have HA:A=M+1:=by omega
      have Ha:a=M:=min_eq_left (by omega)
      have Hx:b+a-rr+1=z:=by dsimp [A] at *;omega
      unfold scoreParityBit;omega
  refine ⟨a,R,ha,hRS',?_⟩
  dsimp only
  rw [hscore]
  constructor
  · intro i hi
    by_cases H:i∈R
    · rw [ite_eq_left H]
      intro H'
      have hU:i∈U j:=mem_filter.mpr ⟨hi,H'.symm⟩
      exact (mem_sdiff.mp (hRS H)).2 hU
    · rw [ite_eq_right H]
      intro H'
      exact H (hLR (mem_filter.mpr ⟨hi,H'.symm⟩))

  · intro i hi H
    have hW:i∈W j:=mem_filter.mpr ⟨hi,H.symm⟩
    have Hpos:=card_pos.mpr ⟨i,hW⟩
    omega

#print axioms multiParentLockedChoice
end
end ClackyTLIR
