import Cost
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000


def claimsAt (O : SimpleGraph V) (P : Finset V) (x : V) := ∃ v ∈ P, O.Adj v x

def hidden (O : SimpleGraph V) (p : V → ℕ) (P : Finset V) :=
  univ.filter fun i => p i=0 ∧ ¬claimsAt O P i

def toll (K : SimpleGraph V) (D W : Finset V) (i : V) : ℕ :=
  (K.neighborFinset i ∩ D).card + if i ∈ W then 1 else 0

def room (K O : SimpleGraph V) (W : Finset V) (u : V) :=
  (O.neighborFinset u).filter fun w => free K O w ∧ w ∉ W

def pointed (K O : SimpleGraph V) (P W : Finset V) (u w : V) :=
  u ∈ P ∧ room K O W u = {w}

def Bill (K O : SimpleGraph V) (p : V → ℕ) (P W : Finset V) :=
  ∀ s : Finset V, (∀ i ∈ s, p i=1 → i ∈ P) →
    (∀ i ∈ s, i ∉ hidden O p P) →
    (∑ i ∈ s, toll K (hidden O p P) W i) ≤ 4 → 0 ≤ loss K O W s

structure StateCut (G : SimpleGraph V) (p : V → ℕ) (P W : Finset V) : Prop where
  live : ∀ u ∈ P, p u=1 ∧ (∃ v ∈ P, (parityBad G p).Adj u v) ∧
    (room (parityBad G p) (parityOptionalHost G p) W u).Nonempty
  used : ∀ w ∈ W, p w=0 ∧ dg (parityBad G p) w=1 ∧ dg (parityOptionalHost G p) w=3 ∧
    ∀ u ∈ P, ∀ v ∈ P, (parityOptionalHost G p).Adj u w → (parityOptionalHost G p).Adj v w → u=v
  test : Bill (parityBad G p) (parityOptionalHost G p) p P W

section
variable {K O : SimpleGraph V} {D E W P Q S : Finset V} {p : V → ℕ} {x y v : V}

omit [Fintype V] in
lemma hidden_sub_aux (hq : Q ⊆ P) (hn : ¬ claimsAt O P x) : ¬ claimsAt O Q x := by
  rintro ⟨v,hv,he⟩
  exact hn ⟨v,hq hv,he⟩

lemma hidden_sub (O : SimpleGraph V) (p : V → ℕ) (hq : Q ⊆ P) :
    hidden O p P ⊆ hidden O p Q := by
  intro x hx
  obtain ⟨_,h,h'⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_univ _,h,hidden_sub_aux hq h'⟩

lemma visible (p : V → ℕ) (hu : v ∈ P) (hx : O.Adj v x) :
    x ∉ hidden O p P := fun h => (mem_filter.mp h).2.2 ⟨_,hu,hx⟩

lemma active_visible (O : SimpleGraph V) (P : Finset V) (hv : p v=1) :
    v ∉ hidden O p P := by simp [hidden,hv]

lemma room_mem : x ∈ room K O W v ↔ O.Adj v x ∧ free K O x ∧ x ∉ W := by
  simp [room]

lemma pointed_data (h : pointed K O P W v x) : O.Adj v x ∧ free K O x ∧ x ∉ W :=
  room_mem.mp (h.2.symm ▸ mem_singleton_self _)

lemma toll_base (K : SimpleGraph V) (D W : Finset V) (x : V) :
    toll K D W x ≤ dg K x + if x ∈ W then 1 else 0 := by
  unfold toll
  rw [dg_eq,←card_neighborFinset_eq_degree]
  exact Nat.add_le_add (card_le_card inter_subset_left) le_rfl

lemma toll_save (W : Finset V) (h : K.Adj x y) (hy : y ∉ D) :
    toll K D W x + 1 ≤ dg K x + if x ∈ W then 1 else 0 := by
  have sub : K.neighborFinset x ∩ D ⊆ K.neighborFinset x := inter_subset_left
  have ne : K.neighborFinset x ∩ D ≠ K.neighborFinset x := by
    intro he
    exact hy (mem_inter.mp (show y ∈ K.neighborFinset x ∩ D by
      rw [he];exact (K.mem_neighborFinset _ _).mpr h)).2
  have hh := card_lt_card (show K.neighborFinset x ∩ D ⊂ K.neighborFinset x from
    ⟨sub,fun r => ne (Subset.antisymm sub r)⟩)
  unfold toll
  rw [dg_eq,←card_neighborFinset_eq_degree]
  omega

lemma toll_down (K : SimpleGraph V) (W : Finset V) (hde : D ⊆ E) (hx : x ∈ S)
    (hn : x ∉ W) :
    (∑ i ∈ S, toll K D W i) + 1 ≤ ∑ i ∈ S, toll K E (insert x W) i := by
  rw [←add_sum_erase _ _ hx,←add_sum_erase S (toll K E (insert x W)) hx]
  have atom (i : V) : (K.neighborFinset i ∩ D).card ≤ (K.neighborFinset i ∩ E).card :=
    card_le_card (inter_subset_inter (Subset.refl _) hde)
  have sumle : (∑ i ∈ S.erase x, toll K D W i) ≤ ∑ i ∈ S.erase x, toll K E (insert x W) i := by
    apply sum_le_sum
    intro i hi
    simp only [toll,mem_insert,(mem_erase.mp hi).1,false_or]
    exact Nat.add_le_add (atom i) le_rfl
  have h : toll K D W x + 1 ≤ toll K E (insert x W) x := by
    simpa [toll,hn] using atom x
  omega

lemma toll_free (K : SimpleGraph V) (S D W : Finset V) (T : Finset V) (ht : T ⊆ D)
    (hc : T.card=4) (hb : (∑ i ∈ S, toll K D W i) < 4) :
    ∃ x ∈ T, ∀ i ∈ S, ¬ K.Adj x i := by
  let F (i : V) := K.neighborFinset i ∩ D
  have h1 : (S.biUnion F).card ≤ ∑ i ∈ S, toll K D W i := by
    apply card_biUnion_le.trans
    exact sum_le_sum fun i _ => Nat.le_add_right _ _
  obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card (h1.trans_lt (hb.trans_eq hc.symm))
  refine ⟨x,hx,?_⟩
  intro i hi he
  exact hn (mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨(K.mem_neighborFinset _ _).mpr he.symm,ht hx⟩⟩)

end

#print axioms toll_free
#print axioms toll_save
#print axioms toll_down
end
end ClackyTLIR.Split
