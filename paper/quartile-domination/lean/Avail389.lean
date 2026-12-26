import Press389

/-! Capacity, common-neighbour exclusions and admissible edge counts. -/
open Finset SimpleGraph
namespace WoW389.Lottery
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def active (F : Finset V) := univ.filter (live G F)
def tiny (F : Finset V) (v : V) (i : ℕ) := (near G F v).filter fun z => G.degree z = i
def avail (F : Finset V) (v : V) := univ.filter (allowed G F v)
def excluded (F : Finset V) (v : V) (i : ℕ) :=
  (tiny G F v i).biUnion fun z => (G.neighborFinset z).erase v

variable {F : Finset V} {v u : V}

theorem active_mem : v ∈ active G F ↔ live G F v := by simp [active]
theorem tiny_mem (i : ℕ) : u ∈ tiny G F v i ↔ (G.Adj v u ∧ live G F u) ∧ G.degree u = i :=
  by simp [tiny,near]

theorem near_sub (F : Finset V) (v : V) : near G F v ⊆ G.neighborFinset v := filter_subset _ _
theorem near_cap (ht : tight G F) (hv : live G F v) :
    ∑ z ∈ near G F v, wt (G.degree z) ≤ cap (G.degree v) := by
  simpa [room,hv] using ht v hv.1.1

theorem near_small (ht : tight G F) (hv : live G F v) :
    (near G F v).card*216972 ≤ cap (G.degree v) := by
  have h : ∀ z ∈ near G F v, 216972 ≤ wt (G.degree z) :=
    fun z hz => (test_ok (((mem_near G).mp hz).2.2)).1.2.2.1
  simpa using (sum_le_sum h).trans (near_cap G ht hv)

theorem tiny_degree (ht : tight G F) (hv : live G F v) (hd : G.degree v ≤ 4) :
    (near G F v).card ≤ 1 := by
  have h1 := near_small G ht hv
  have h2 := (test_ok hv.2).1.2.2.2.2.2 hd
  omega

theorem tiny_adj (ht : tight G F) (hv : live G F v) (i : ℕ)
    (hp : 0 < (tiny G F v i).card) : wt (G.degree v) ≤ cap i := by
  obtain ⟨z,hz⟩ := card_pos.mp hp
  obtain ⟨⟨hz,hl⟩,hd⟩ := (tiny_mem G i).mp hz
  rw [← hd]
  exact le_trans (single_le_sum (f := fun u => wt (G.degree u)) (fun _ _ => Nat.zero_le _)
    ((mem_near G).mpr ⟨hz.symm,hv⟩)) (near_cap G ht hl)

theorem exclusions (F : Finset V) (v : V) (i : ℕ) :
    (excluded G F v i).card ≤ (tiny G F v i).card * (i-1) := by
  apply card_biUnion_le.trans
  have h : ∀ z ∈ tiny G F v i, ((G.neighborFinset z).erase v).card = i-1 := by
    intro z hz
    obtain ⟨⟨hz,_⟩,hd⟩ := (tiny_mem G i).mp hz
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hz.symm),card_neighborFinset_eq_degree,hd]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,Nat.cast_id]

theorem available (hv : live G F v) :
    G.degree v ≤ (avail G F v).card + (near G F v).card +
      2*(tiny G F v 3).card + 3*(tiny G F v 4).card := by
  let X := avail G F v
  let N := near G F v
  let E := excluded G F v
  have hs : G.neighborFinset v ⊆ X ∪ N ∪ E 3 ∪ E 4 := by
    intro u hu
    by_cases h4 : u ∈ E 4
    · exact mem_union_right _ h4
    refine mem_union_left _ ?_
    by_cases h3 : u ∈ E 3
    · exact mem_union_right _ h3
    refine mem_union_left _ ?_
    have he := (G.mem_neighborFinset _ _).mp hu
    by_cases hn : live G F u
    · exact mem_union_right _ ((mem_near G).mpr ⟨he,hn⟩)
    refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he,hv,
      disjoint_left.mp hv.1.2 hu,hn,?_⟩)
    intro z hz hd hvz hzu
    have hx : u ∈ E (G.degree z) := mem_biUnion.mpr
      ⟨z,(tiny_mem G _).mpr ⟨⟨hvz.symm,hz⟩,rfl⟩,
        mem_erase.mpr ⟨he.ne.symm,(G.mem_neighborFinset _ _).mpr hzu⟩⟩
    have h0 := hz.2.1
    rcases (show G.degree z = 3 ∨ G.degree z = 4 by omega) with h|h
    · exact h3 (h ▸ hx)
    · exact h4 (h ▸ hx)
  have h0 := card_le_card hs
  rw [card_neighborFinset_eq_degree] at h0
  have h1 := card_union_le X N
  have h2 := card_union_le (X ∪ N) (E 3)
  have h3 := card_union_le (X ∪ N ∪ E 3) (E 4)
  have h4 := exclusions G F v 3
  have h5 := exclusions G F v 4
  unfold X N E at *
  omega

theorem raw_cap (ht : tight G F) (hv : live G F v) :
    let x := (tiny G F v 3).card
    let y := (tiny G F v 4).card
    let u := (near G F v).card
    x + y ≤ u ∧ x*wt 3 + y*wt 4 + (u-x-y)*216972 ≤ cap (G.degree v) := by
  let T := tiny G F v 3 ∪ tiny G F v 4
  let N := near G F v
  have hs : T ⊆ N := union_subset (filter_subset _ _) (filter_subset _ _)
  have hd : Disjoint (tiny G F v 3) (tiny G F v 4) := by
    exact disjoint_left.mpr fun z h h' => by
      have := (mem_filter.mp h).2
      have := (mem_filter.mp h').2
      omega
  have he : T.card = (tiny G F v 3).card + (tiny G F v 4).card := card_union_of_disjoint hd
  have hf : ∀ i, ∑ z ∈ tiny G F v i, wt (G.degree z) = (tiny G F v i).card * wt i := by
    intro i
    rw [sum_congr rfl (g := fun _ => wt i) (fun _ h => by rw [(mem_filter.mp h).2])]
    simp
  have h0 := near_cap G ht hv
  rw [← sum_sdiff hs] at h0
  have hw : ∑ z ∈ T, wt (G.degree z) = (tiny G F v 3).card * wt 3 +
      (tiny G F v 4).card * wt 4 := by unfold T; rw [sum_union hd,hf,hf]
  have h1 : ∀ z ∈ N \ T, 216972 ≤ wt (G.degree z) :=
    fun z hz => (test_ok (((mem_near G).mp (mem_sdiff.mp hz).1).2.2)).1.2.2.1
  have h2 := sum_le_sum h1
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_sdiff_of_subset hs,he] at h2
  rw [hw] at h0
  have h3 := card_le_card hs
  rw [he] at h3
  dsimp only
  unfold N at *
  constructor
  · exact h3
  · rw [Nat.sub_sub]
    rw [add_comm]
    exact (Nat.add_le_add_right h2 _).trans h0

#print axioms available
#print axioms raw_cap
end
end WoW389.Lottery
