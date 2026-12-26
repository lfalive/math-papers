import CenterLocal
namespace ClackyTLIR.Stars
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

def ok (d q x : V → ℕ) (R : SimpleGraph V) (v w : V) :=
  if R.Adj v w then red (d v) (x v) (q v) ≠ red (d w) (x w) (q w)
  else blue (x v) (q v) ≠ blue (x w) (q w)

omit [Fintype V] in
theorem ok_flip {d q x : V → ℕ} {R : SimpleGraph V} {v w : V}
    (h : ok d q x R v w) : ok d q x R w v := by
  unfold ok at *
  by_cases hh : R.Adj v w
  · rw [ite_eq_left hh] at h
    rw [ite_eq_left hh.symm];exact h.symm
  · rw [ite_eq_right hh] at h
    rw [ite_eq_right (fun he => hh he.symm)];exact h.symm

/-- Reserve one crossing edge per later neighbor at each center, so
removing a later edge can be compensated exactly. -/
theorem numerical (K : SimpleGraph V) (b d q height : V → ℕ) (S : V → Finset V)
    (hinj : Function.Injective height)
    (hS : ∀ v, S v = (K.neighborFinset v).filter fun w => height w < height v)
    (s : V → State V) (st : ∀ v, Local b d q (dg K) S v (s v) s) :
    ∃ (R : SimpleGraph V) (t : V → ℕ), R ≤ K ∧ (∀ v, t v ≤ dg K v) ∧
      (∀ v, dg K v ≤ 1 → t v = 0) ∧ ∀ v w, K.Adj v w →
        ok d q (fun i => b i + t i - dg R i) R v w := by
  classical
  have hh (v w : V) (hw : w ∈ S v) : height w < height v :=
    (mem_filter.mp ((hS v) ▸ hw : w ∈ (K.neighborFinset v).filter fun y => height y < height v)).2
  have hSadj (v w : V) (hw : w ∈ S v) : K.Adj v w := by
    rw [hS] at hw
    exact (K.mem_neighborFinset v w).mp (mem_filter.mp hw).1
  have hm (v : V) : (S v).card ≤ dg K v := by
    rw [hS,dg_eq,←card_neighborFinset_eq_degree];exact card_le_card (filter_subset _ _)
  let R:SimpleGraph V :=
    { Adj:=fun v w=>w∈(s v).2∨v∈(s w).2
      symm:=⟨fun _ _ h=>h.symm⟩
      loopless:=⟨fun v h=> (K.ne_of_adj (hSadj v v ((st v).sub (h.elim id id)))) rfl⟩ }
  have hR:R≤K := by
    intro v w h
    rcases h with h|h
    · exact hSadj v w ((st v).sub h)
    · exact (hSadj w v ((st w).sub h)).symm
  let out (v:V):= (R.neighborFinset v).filter (fun w=>height v<height w)
  have hIn (v w:V) : w∈S v → (R.Adj v w↔w∈(s v).2) := by
    intro H
    have Hlt:=hh v w H
    change (w∈(s v).2∨v∈(s w).2)↔_
    constructor
    · rintro (h|h)
      · exact h
      · exact False.elim ((not_lt_of_ge Hlt.le) (hh w v ((st w).sub h)))
    · exact Or.inl
  have hdecomp (v:V): R.neighborFinset v=(s v).2∪out v := by
    ext w
    constructor
    · intro H
      have Hk:=hR ((R.mem_neighborFinset v w).mp H)
      have Hne:height w≠height v:=fun h=>K.ne_of_adj Hk (hinj h).symm
      rcases lt_or_gt_of_ne Hne with Hlt|Hlt
      · have Hw:w∈S v:=by rw [hS];exact mem_filter.mpr ⟨(K.mem_neighborFinset v w).mpr Hk,Hlt⟩
        exact mem_union_left _ ((hIn v w Hw).mp ((R.mem_neighborFinset v w).mp H))
      · exact mem_union_right _ (mem_filter.mpr ⟨H,Hlt⟩)
    · intro H
      rcases mem_union.mp H with H|H
      · exact (R.mem_neighborFinset v w).mpr (Or.inl H)
      · exact (mem_filter.mp H).1
  have hDis (v:V):Disjoint (s v).2 (out v) := by
    apply Finset.disjoint_left.mpr
    intro w Hw Ho
    exact not_lt_of_ge (hh v w ((st v).sub Hw)).le (mem_filter.mp Ho).2
  have hdeg (v:V):dg R v=(s v).2.card+(out v).card := by
    rw [dg_eq,←card_neighborFinset_eq_degree,hdecomp,card_union_of_disjoint (hDis v)]
  have hOut (v:V):out v⊆K.neighborFinset v\S v := by
    intro w hw
    have H:=mem_filter.mp hw
    refine mem_sdiff.mpr ⟨(K.mem_neighborFinset v w).mpr (hR ((R.mem_neighborFinset v w).mp H.1)),?_⟩
    intro H';exact not_lt_of_ge H.2.le (hh v w H')

  let t (v : V) := if 2 ≤ dg K v then (s v).1+(out v).card else 0
  have ht (v : V) : t v ≤ dg K v := by
    dsimp only [t]
    split
    · have hcut : S v ⊆ K.neighborFinset v := by rw [hS];exact filter_subset _ _
      have h := card_le_card (hOut v)
      rw [card_sdiff_of_subset hcut,card_neighborFinset_eq_degree,←dg_eq] at h
      have h1 := (st v).bound
      have h2 := hm v
      omega
    · exact Nat.zero_le _
  have ht0 (v : V) (hv : dg K v ≤ 1) : t v = 0 := by
    exact ite_eq_right (show ¬ 2 ≤ dg K v by omega)
  let x (v : V) := b v + t v - dg R v
  have hcx (v : V) (hc : 2 ≤ dg K v) : x v = raw (b v) (s v) := by
    dsimp only [x,t,raw]
    rw [ite_eq_left hc,hdeg];omega
  have hlow (w v : V) (h : K.Adj w v) (hw : dg K w ≤ 1) :
      dg R w = if R.Adj v w then 1 else 0 := by
    have uni (z : V) (hz : R.Adj w z) : z=v := by
      rw [dg_eq,←card_neighborFinset_eq_degree] at hw
      exact card_le_one.mp hw z ((K.mem_neighborFinset _ _).mpr (hR hz)) v
        ((K.mem_neighborFinset _ _).mpr h)
    rw [dg_eq,←card_neighborFinset_eq_degree]
    by_cases had : R.Adj v w
    · have he : R.neighborFinset w = {v} := eq_singleton_iff_unique_mem.mpr
        ⟨(R.mem_neighborFinset _ _).mpr had.symm,fun z hz => uni z ((R.mem_neighborFinset _ _).mp hz)⟩
      rw [he,card_singleton,ite_eq_left had]
    · have he : R.neighborFinset w = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        intro z hz
        have hr := (R.mem_neighborFinset _ _).mp hz
        exact had ((uni z hr) ▸ hr.symm)
      rw [he,card_empty,ite_eq_right had]
  have later (v w : V) (h : K.Adj v w) (hl : height w < height v) : ok d q x R v w := by
    have hsw : w ∈ S v := by rw [hS];exact mem_filter.mpr ⟨(K.mem_neighborFinset _ _).mpr h,hl⟩
    have hie := hIn v w hsw
    have vx : x v = raw (b v) (s v) := by
      by_cases hbig : 2 ≤ dg K v
      · exact hcx v hbig
      have hv : dg K v ≤ 1 := by omega
      have he : out v = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        intro i hi
        obtain ⟨hi,hgt⟩ := mem_filter.mp hi
        have hi' := hR ((R.mem_neighborFinset _ _).mp hi)
        have he : i=w := by
          rw [dg_eq,←card_neighborFinset_eq_degree] at hv
          exact card_le_one.mp hv _ ((K.mem_neighborFinset _ _).mpr hi') _
            ((K.mem_neighborFinset _ _).mpr h)
        subst i;omega
      dsimp only [x,raw]
      rw [hdeg,he,card_empty,(st v).leaf hv,ht0 v hv,add_zero,add_zero]
    have wx : x w = previous (b w) (dg K w) (s w) (if R.Adj v w then 1 else 0) := by
      unfold previous
      split
      · rename_i hc;exact hcx w hc
      · have hw : dg K w ≤ 1 := by omega
        dsimp only [x];rw [ht0 w hw,add_zero,hlow w v h.symm hw]
    have hu := (st v).sep w hsw
    unfold ok
    rw [vx,wx]
    by_cases he : R.Adj v w
    · rw [ite_eq_left he,ite_eq_left he]
      rw [ite_eq_left (hie.mp he)] at hu
      exact hu
    · rw [ite_eq_right he,ite_eq_right he]
      rw [ite_eq_right (fun h => he (hie.mpr h))] at hu
      exact hu
  refine ⟨R,t,hR,ht,ht0,?_⟩
  intro v w h
  rcases lt_or_gt_of_ne (hinj.ne h.ne) with e|e
  · exact ok_flip (later w v h.symm e)
  · exact later v w h e

#print axioms numerical
end
end ClackyTLIR.Stars
