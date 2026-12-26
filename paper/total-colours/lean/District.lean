import Nineteen
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000


/-- Remove edges incident to vertices of H-degree below three.
The degrees for this test are those in H, evaluated just once. -/
def major (H : SimpleGraph V) : SimpleGraph V where
  Adj i j := H.Adj i j ∧ 3 ≤ dg H i ∧ 3 ≤ dg H j
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem label_major (H : SimpleGraph V) : ∃ c, ColourBlocks H c ∧
    ∀ i, (major H).Reachable i (c i) := by
  let M := major H
  have choose (t : M.ConnectedComponent) : ∃ i, M.connectedComponentMk i=t := by
    induction t using ConnectedComponent.ind with
    | h i => exact ⟨i,rfl⟩
  choose f hf using choose
  refine ⟨fun i => f (M.connectedComponentMk i),?_,?_⟩
  · intro i j he hi hj
    exact congrArg f (ConnectedComponent.sound (show M.Adj i j from ⟨he,hi,hj⟩).reachable)
  intro i
  exact ConnectedComponent.exact (hf _).symm

def LocalFans (H : SimpleGraph V) :=
  ∀ (s : Finset V) (u v : V → V), (∀ i ∈ s, TwinFans H (u i) (v i) i) →
    (s : Set V).PairwiseDisjoint (fun i => region H (u i) (v i)) →
    ∀ r, (∀ i ∈ s, (major H).Reachable i r) → s.card ≤ 3

def SmallDistricts (H : SimpleGraph V) :=
  ∀ t, ((fours H).filter fun i => (major H).Reachable i t).card ≤ 19

lemma label_fans {H : SimpleGraph V} (h : LocalFans H) : ∃ c, ColourBlocks H c ∧ ByBlock H c := by
  obtain ⟨c,hc,hc'⟩ := label_major H
  refine ⟨c,hc,?_⟩
  intro s u v ht hd r hr
  apply h s u v ht hd r
  intro i hi
  rw [←hr i hi]
  exact hc' _

theorem label_limit {H : SimpleGraph V} (h : SmallDistricts H) : ∃ c, ColourBlocks H c ∧ ByBlock H c := by
  obtain ⟨c,hc,hc'⟩ := label_major H
  refine ⟨c,hc,sparse_local hc ?_⟩
  intro t
  apply le_trans _ (h t)
  apply card_le_card
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,he ▸ hc' i⟩

#print axioms label_major
#print axioms label_fans
#print axioms label_limit
end
end ClackyTLIR.Split
