import CutBase
import ParityMatchingSum
import StarBase
namespace ClackyTLIR
open SimpleGraph Finset
noncomputable section
variable {V : Type*} [Fintype V]

/-- Vertices of residual degree at least two may be adjacent.
They use crossing edges with receivers of residual degree zero. -/
structure ReservoirCut (G : SimpleGraph V) (p : V → ℕ) : Prop where
  bits : ∀ v, p v ≤ 1
  clean : ∀ v w, (parityOptionalHost G p).Adj v w →
    2 ≤ dg (parityBad G p) v → dg (parityBad G p) w = 0
  room : ∀ v, 2 ≤ dg (parityBad G p) v → dg (parityBad G p) v ≤ dg (parityOptionalHost G p) v
  singles : ∀ v w, (parityBad G p).Adj v w →
    dg (parityBad G p) v ≤ 1 → dg (parityBad G p) w ≤ 1 →
    3 ≤ dg (parityOptionalHost G p) v + dg (parityOptionalHost G p) w ∨
    ∃ z, (parityOptionalHost G p).Adj v z ∧ dg (parityBad G p) z = 0

theorem dg_pos_of_adj {H : SimpleGraph V} {v w : V} (h : H.Adj v w) : 1 ≤ dg H v := by
  classical
  rw [dg_eq,←card_neighborFinset_eq_degree]
  exact card_pos.mpr ⟨w,(H.mem_neighborFinset _ _).mpr h⟩

end
end ClackyTLIR
namespace ClackyTLIR.Stars
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

def outside (K J : SimpleGraph V) : SimpleGraph V where
  Adj v w := J.Adj v w ∧ dg K v ≤ 1 ∧ dg K w ≤ 1
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun v h => J.loopless.irrefl v h.1⟩

structure Prepared (G : SimpleGraph V) (p : V → ℕ) (A : SimpleGraph V) : Prop where
  base : parityBlueBase G p ≤ A
  bound : A ≤ parityBlueBase G p ⊔ parityOptionalHost G p
  reserve : ∀ v w, 2 ≤ dg (parityBad G p) v → (parityOptionalHost G p).Adj v w → ¬A.Adj v w
  safe : ∀ v w, (parityBad G p).Adj v w →
    dg (parityBad G p) v ≤ 1 → dg (parityBad G p) w ≤ 1 →
    RawPairSafe (dg G v) (dg G w) (dg A v) (dg A w)

theorem Prepared.le {G A : SimpleGraph V} {p : V → ℕ} (h : Prepared G p A) : A ≤ G := by
  intro v w ha
  rcases h.bound ha with h'|h'
  · exact h'.1
  · exact h'.1

theorem Prepared.contains {G A : SimpleGraph V} {p : V → ℕ} (h : Prepared G p A) :
    parityBad G p ≤ A := fun _ _ h' => h.base ⟨h'.1,h'.2.1⟩

/-- Solve the isolated-edge constraints simultaneously, without using
any optional edge incident to a center. Leaves may receive additions. -/
theorem prepare {G : SimpleGraph V} {p : V → ℕ} (hc : ReservoirCut G p) :
    ∃ A : SimpleGraph V, Prepared G p A := by
  classical
  let K := parityBad G p
  let B := parityBlueBase G p
  let O := parityOptionalHost G p
  let M := outside K K
  let U := outside K O
  have hle : M ≤ K := fun _ _ h => h.1
  have matchM (v : V) : dg M v ≤ 1 := by
    by_cases h : dg K v ≤ 1
    · exact (DengQiu.dg_mono hle v).trans h
    rw [dg_eq,←card_neighborFinset_eq_degree]
    have he : M.neighborFinset v = ∅ := by
      ext w; simp only [mem_neighborFinset,notMem_empty,iff_false]
      exact fun hh => h hh.2.1
    rw [he,card_empty];decide
  have full (v w : V) (hm : M.Adj v w) : dg U v = dg O v := by
    have he : U.neighborFinset v = O.neighborFinset v := by
      ext z;rw [mem_neighborFinset,mem_neighborFinset]
      refine ⟨fun h => h.1,fun h => ⟨h,hm.2.1,?_⟩⟩
      by_contra! h2
      have h0 := hc.clean z v h.symm h2
      have hp := dg_pos_of_adj hm.1
      change dg K v = 0 at h0
      omega
    rw [dg_eq,dg_eq O,←card_neighborFinset_eq_degree,←card_neighborFinset_eq_degree,he]
  have hd (v w : V) (h : M.Adj v w) (h' : U.Adj v w) : False := h'.1.2.1 h.1.2.1
  have hcap (v w : V) (h : M.Adj v w) :
      3 ≤ dg U v + dg U w ∨ ∃ z, U.Adj v z ∧ dg M z = 0 := by
    rw [full v w h,full w v h.symm]
    rcases hc.singles v w h.1 h.2.1 h.2.2 with hh|⟨z,hz,hz'⟩
    · exact .inl hh
    have hz0 : dg K z = 0 := hz'
    have hu : dg M z ≤ dg K z := DengQiu.dg_mono hle z
    exact .inr ⟨z,⟨hz,h.2.1,by omega⟩,by omega⟩
  let d (v : V) : ℤ := 2*(dg B v : ℤ) - dg G v
  obtain ⟨T,ht,hsep⟩ := Choice.matching_choice_extra M U d matchM hd hcap
  have he (v : V) : dg (B ⊔ T) v = dg B v + dg T v :=
    dg_union_add (H:=B) (J:=T) (fun _ _ h h' => (ht h').1.2.1 h.2) v
  refine ⟨B ⊔ T,le_sup_left,sup_le_sup_left (show T ≤ O from fun _ _ h => (ht h).1) B,?_,?_⟩
  · intro v w hv ho ha
    rcases ha with ha|ha
    · exact ho.2.1 ha.2
    · have hn := (ht ha).2.1
      change 2 ≤ dg K v at hv
      omega
  · intro v w h hv hw
    have hn := hsep v w ⟨h,hv,hw⟩
    dsimp [d] at hn
    rw [he,he]
    unfold RawPairSafe
    omega

#print axioms prepare
end
end ClackyTLIR.Stars
