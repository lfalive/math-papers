import PairOffsets
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000

open Stars
variable {G : SimpleGraph V} {p : V → ℕ}

lemma count_room (G : SimpleGraph V) (p : V → ℕ) (v : V) :
    dg (parityBlueBase G p) v + dg (parityOptionalHost G p) v ≤ dg G v := by
  let B := parityBlueBase G p
  let O := parityOptionalHost G p
  have h : B ⊔ O ≤ G := sup_le (fun _ _ h => h.1) (fun _ _ h => h.1)
  have he := DengQiu.dg_mono h v
  rw [dg_union_add (H:=B) (J:=O) (fun _ _ h h' => h'.2.1 h.2)] at he
  exact he

lemma contains (G : SimpleGraph V) (p : V → ℕ) :
    parityBad G p ≤ parityBlueBase G p := fun _ _ h => ⟨h.1,h.2.1⟩

/-- Solve using proposed initial counts. No edges across the cut
have been chosen yet. In the end we keep the solution on side zero. -/
theorem virtual_counts {J : V → Finset V} {a : V → ℕ}
    (hc : GoodCut G p) (ha : Initial G p J a) :
    ∃ (R : SimpleGraph V) (t : V → ℕ), R ≤ parityBad G p ∧
      (∀ v, t v ≤ dg (parityBad G p) v) ∧ (∀ v, dg (parityBad G p) v ≤ 1 → t v = 0) ∧
      ∀ v w, (parityBad G p).Adj v w →
        ok (dg G) (blueParity G p)
          (fun i => dg (parityBlueBase G p) i + a i + t i - dg R i) R v w := by
  classical
  let K := parityBad G p
  let O := parityOptionalHost G p
  let B := parityBlueBase G p
  let b (v : V) := dg B v + a v
  have lo (v : V) : dg K v ≤ b v := (DengQiu.dg_mono (contains G p) v).trans (Nat.le_add_right _ _)
  have hiB (v : V) : b v ≤ dg G v := (Nat.add_le_add_left (ha.small v) _).trans (count_room G p v)
  let n := Fintype.card V
  let idx (v : V) := (Fintype.equivFin V v).val
  have hi (v : V) : idx v < n := (Fintype.equivFin V v).isLt
  let height (v : V) := if 2 ≤ dg K v then n+idx v else idx v
  have hinj : Function.Injective height := by
    intro v w he
    apply (Fintype.equivFin V).injective
    apply Fin.ext
    change idx v = idx w
    have := hi v
    have := hi w
    dsimp [height] at he
    split_ifs at he <;> omega
  let S (v : V) := (K.neighborFinset v).filter (fun w => height w < height v)
  have hh (v w : V) (hw : w ∈ S v) : height w < height v := (mem_filter.mp hw).2
  have hm (v : V) : (S v).card ≤ dg K v := by
    rw [dg_eq,←card_neighborFinset_eq_degree];exact card_le_card (filter_subset _ _)
  have ch (v : V) (old : V → State V) :
      ∃ s, Local b (dg G) (blueParity G p) (dg K) S v s old := by
    by_cases h : 2 ≤ dg K v
    · apply local_center _ _ _ _ _ _ _ h ((hm v).trans (lo v)) _ (blueParity_le _ _ _)
      have h1 : dg K v ≤ dg O v := hc.half v
      have h2 : dg B v + dg O v ≤ dg G v := count_room G p v
      have h3 := hm v
      dsimp only [b]
      rw [ha.center v h,add_zero]
      omega
    · have hv : dg K v ≤ 1 := by omega
      apply local_leaf _ _ _ _ _ _ _ hv (hm v)
      intro w hw
      have hvw := (K.mem_neighborFinset _ _).mp (mem_filter.mp hw).1
      have hw1 : dg K w ≤ 1 := by
        have hlt := hh v w hw
        have := hi v
        dsimp [height] at hlt
        split_ifs at hlt <;> omega
      refine ⟨hw1,(dg_pos_of_adj hvw).trans (lo _),(dg_pos_of_adj hvw.symm).trans (lo _),
        hiB _,hiB _,hvw.2.2,?_,ha.safe v w hvw hv hw1⟩
      have h1 := hvw.2.1
      have h2 := hvw.2.2
      unfold blueParity;omega
  obtain ⟨s,hs⟩ := choose_ordered _ _ _ _ _ height hh ch
  exact numerical K b (dg G) (blueParity G p) height S hinj (fun _ => rfl) s hs


#print axioms virtual_counts
end
end ClackyTLIR.Split
