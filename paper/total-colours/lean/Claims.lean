import SplitCut
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000

variable {K O : SimpleGraph V} {v w : V}

def narrow (K O : SimpleGraph V) (v : V) := dg K v = 1 ∧ dg O v = 2

/-- An isolated uncut edge with two narrow ends shares one claim. -/
def key (K O : SimpleGraph V) (v : V) : Finset V :=
  insert v ((K.neighborFinset v).filter fun w => narrow K O v ∧ narrow K O w)

lemma key_mem (K O : SimpleGraph V) (v : V) : v ∈ key K O v :=
  mem_insert_self _ _

lemma key_adj {v w : V} (h : K.Adj v w) (hv : narrow K O v) : K.neighborFinset v = {w} := by
  apply eq_singleton_iff_unique_mem.mpr
  have hw := (K.mem_neighborFinset _ _).mpr h
  have hc : (K.neighborFinset v).card ≤ 1 := by rw [card_neighborFinset_eq_degree,←dg_eq,hv.1]
  exact ⟨hw,fun i hi => card_le_one.mp hc _ hi _ hw⟩

lemma same_key (h : K.Adj v w) (hv : narrow K O v) (hw : narrow K O w) :
    key K O v = key K O w := by
  rw [key,key,key_adj h hv,key_adj h.symm hw]
  simp [filter_singleton,hv,hw]
  exact pair_comm _ _

def pool (O : SimpleGraph V) (r : Finset V) :=
  r.biUnion fun v => (O.neighborFinset v).image (fun u => (u,v))

lemma pool_mem (K O : SimpleGraph V) {u v : V} (h : O.Adj u v) : (u,v) ∈ pool O (key K O v) :=
  mem_biUnion.mpr ⟨v,key_mem _ _ _,mem_image.mpr ⟨u,(O.mem_neighborFinset _ _).mpr h.symm,rfl⟩⟩

lemma pool_bound (h : ∀ i, dg K i + dg O i ≤ 4) (v : V) :
    (pool O (key K O v)).card ≤ 4 := by
  apply card_biUnion_le.trans
  have ht : ∀ i : V, ((O.neighborFinset i).image fun u => (u,i)).card ≤ dg O i := by
    intro i
    rw [dg_eq,←card_neighborFinset_eq_degree]
    exact card_image_le
  apply (sum_le_sum (fun i _ => ht i)).trans
  let s := (K.neighborFinset v).filter fun w => narrow K O v ∧ narrow K O w
  have he : key K O v = insert v s := rfl
  rw [he,sum_insert (show v ∉ s by simp [s])]
  rcases s.eq_empty_or_nonempty with hs|⟨w,hw⟩
  · rw [hs,sum_empty]; have := h v;omega
  obtain ⟨ha,hv,hw'⟩ := mem_filter.mp hw
  have h1 := key_adj ((K.mem_neighborFinset _ _).mp ha) hv
  have h2 : s = {w} := by simp [s,h1,hv,hw']
  rw [h2,sum_singleton,hv.2,hw'.2]

/-- Hall's condition from disjoint sets of requests, counted before
identifying the two ends of a narrow edge. -/
theorem claim_assignment {I P R : Type*} [Finite I] [DecidableEq P] [DecidableEq R]
    (E : I → Finset P) (tag : P → R) (F : R → Finset P)
    (low : ∀ i, 4 ≤ (E i).card)
    (unique : ∀ i j e, e ∈ E i → e ∈ E j → i=j)
    (cover : ∀ i e, e ∈ E i → e ∈ F (tag e))
    (D : Finset R) (limit : D.card ≤ 3)
    (high : ∀ i e, e ∈ E i → (F (tag e)).card ≤ 4 + if tag e ∈ D then 1 else 0) :
    ∃ f : I → P, (∀ i, f i ∈ E i) ∧ Function.Injective (fun i => tag (f i)) := by
  classical
  let A (i : I) := (E i).image tag
  have hh (s : Finset I) : s.card ≤ (s.biUnion A).card := by
    have hd : (s : Set I).PairwiseDisjoint E := by
      intro i _ j _ hn
      exact disjoint_left.mpr fun e hi hj => hn (unique i j e hi hj)
    have h1 : s.card*4 ≤ (s.biUnion E).card := by
      rw [card_biUnion hd]
      simpa using sum_le_sum (s:=s) (fun i _ => low i)
    have h2 : s.biUnion E ⊆ (s.biUnion A).biUnion F := by
      intro e he
      obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
      exact mem_biUnion.mpr ⟨_,mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ he⟩,cover i e he⟩
    have h3 : ((s.biUnion A).biUnion F).card ≤ (s.biUnion A).card*4 + 3 := by
      apply card_biUnion_le.trans
      have hh : ∑ r ∈ s.biUnion A, (F r).card ≤ ∑ r ∈ s.biUnion A, (4 + if r ∈ D then 1 else 0) := by
        apply sum_le_sum
        intro r hr
        obtain ⟨i,_,hr⟩ := mem_biUnion.mp hr
        obtain ⟨e,he,rfl⟩ := mem_image.mp hr
        exact high i e he
      apply hh.trans
      rw [sum_add_distrib,←sum_filter]
      have hle : ((s.biUnion A).filter fun r => r ∈ D).card ≤ 3 :=
        (card_le_card (fun _ hx => (mem_filter.mp hx).2)).trans limit
      simpa using hle
    have := card_le_card h2
    omega
  obtain ⟨g,hg,hg'⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hh
  choose f hf he using (fun i => mem_image.mp (hg' i))
  exact ⟨f,hf,fun i j hij => hg ((he i).symm.trans (hij.trans (he j)))⟩

#print axioms claim_assignment
#print axioms pool_bound
end
end ClackyTLIR.Split
