import Block
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000

variable {G : SimpleGraph V} {p : V → ℕ}

structure Reserve (G : SimpleGraph V) (p : V → ℕ) (J : V → Finset V) : Prop where
  valid : ∀ v w, w ∈ J v → p v = 0 ∧ (parityOptionalHost G p).Adj v w ∧
    free (parityBad G p) (parityOptionalHost G p) v
  one : ∀ v, 1 ≤ dg (parityBad G p) v → (J v).card ≤ 1
  separate : ∀ v w, (parityBad G p).Adj v w →
    narrow (parityBad G p) (parityOptionalHost G p) v →
    narrow (parityBad G p) (parityOptionalHost G p) w →
    ¬ ((J v).Nonempty ∧ (J w).Nonempty)
  cover : ∀ v w, (parityBad G p).Adj v w → p v = 1 →
    0 < (options (parityBad G p) (parityOptionalHost G p) v).card →
    0 < (options (parityBad G p) (parityOptionalHost G p) w).card →
    (∃ i, v ∈ J i) ∨ (∃ i, w ∈ J i)

def idx (v : V) := (Fintype.equivFin V v).val
lemma idx_inj : Function.Injective (idx : V → ℕ) :=
  fun _ _ he => (Fintype.equivFin V).injective (Fin.ext he)

theorem allocate (hc : GoodCut G p) {c : V → V} (hc' : ColourBlocks (paritySameGraph G) c) (ht : ByBlock (paritySameGraph G) c) : ∃ J, Reserve G p J := by
  classical
  let K := parityBad G p
  let O := parityOptionalHost G p
  let I := {e : V × V // K.Adj e.1 e.2 ∧ p e.1 = 1 ∧ idx e.1 < idx e.2 ∧
    0 < (options K O e.1).card ∧ 0 < (options K O e.2).card}
  let a (i : I) := i.val.1
  let b (i : I) := i.val.2
  have edge (i : I) : K.Adj (a i) (b i) := i.property.1
  have ha (i : I) : p (a i)=1 := i.property.2.1
  have hb (i : I) : p (b i)=1 := (edge i).2.1.symm.trans (ha i)
  have hab (i : I) : idx (a i) < idx (b i) := i.property.2.2.1

  let B (v : V) := if (options K O v).card=1 then (univ : Finset Bool) else {false}
  let T (v : V) := ((options K O v).product (B v)).image fun z => ((v,z.1),z.2)
  have tm (e : Ticket V) (v : V) (h : e ∈ T v) :
      e.1.1=v ∧ O.Adj v e.1.2 ∧ free K O e.1.2 ∧ (e.2=true → (options K O v).card=1) := by
    obtain ⟨⟨x,t⟩,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hx,ht⟩ := mem_product.mp hx
    obtain ⟨hx,hf⟩ := mem_filter.mp hx
    refine ⟨rfl,(O.mem_neighborFinset _ _).mp hx,hf,?_⟩
    change t=true → _
    intro he
    change t ∈ B v at ht
    by_contra hn
    simp [B,hn,he] at ht
  let E (i : I) := T (a i) ∪ T (b i)
  have low (i : I) : 4 ≤ (E i).card := by
    have hdis : Disjoint (T (a i)) (T (b i)) :=
      disjoint_left.mpr fun e h g => (edge i).ne (((tm e _ h).1.symm.trans (tm e _ g).1))
    have size (v : V) (hv : 0 < (options K O v).card) : 2 ≤ (T v).card := by
      have hj : Function.Injective (fun z : V × Bool => ((v,z.1),z.2)) := by
        intro x y he
        simp only [Prod.mk.injEq] at he
        exact Prod.ext he.1.2 he.2
      unfold T
      rw [card_image_of_injective _ hj,show ((options K O v).product (B v)).card =
        (options K O v).card * (B v).card from card_product _ _]
      by_cases hh : (options K O v).card=1
      · simp [B,hh]
      simp [B,hh];omega
    dsimp only [E]
    rw [card_union_of_disjoint hdis]
    exact Nat.add_le_add (size _ i.property.2.2.2.1) (size _ i.property.2.2.2.2)
  have em (i : I) (e : Ticket V) (h : e ∈ E i) :
      (e.1.1=a i ∨ e.1.1=b i) ∧ p e.1.1=1 ∧ O.Adj e.1.1 e.1.2 ∧ free K O e.1.2 ∧
      (e.2=true → scant K O p e.1.1 e.1.2) := by
    rcases mem_union.mp h with h|h
    · obtain ⟨he,ho,hf,hh⟩ := tm e _ h
      rw [he]
      exact ⟨.inl rfl,ha i,ho,hf,fun g => ⟨ha i,dg_pos_of_adj (edge i),hh g,ho,hf⟩⟩
    obtain ⟨he,ho,hf,hh⟩ := tm e _ h
    rw [he]
    exact ⟨.inr rfl,hb i,ho,hf,fun g => ⟨hb i,dg_pos_of_adj (edge i).symm,hh g,ho,hf⟩⟩
  have uniq (i j : I) (e) (hi : e ∈ E i) (hj : e ∈ E j) : i=j := by
    have hm := hc.small e.1.1 (em i e hi).2.1
    change dg K e.1.1 ≤ 1 at hm
    have hij := hab i
    have hji := hab j
    have ei := edge i
    have ej := edge j
    apply Subtype.ext
    change (a i,b i)=(a j,b j)
    rcases (em _ _ hi).1 with h|h <;> rcases (em _ _ hj).1 with h'|h'
    · rw [←h] at ei;rw [←h'] at ej
      exact Prod.ext (h.symm.trans h') (sole hm ei ej)
    · rw [←h] at ei hij;rw [←h'] at ej hji
      rw [sole hm ei ej.symm] at hij;omega
    · rw [←h] at ei hij;rw [←h'] at ej hji
      rw [sole hm ei.symm ej] at hij;omega
    rw [←h] at ei;rw [←h'] at ej
    exact Prod.ext (sole hm ei.symm ej.symm) (h.symm.trans h')
  have info (i : I) (e : Ticket V) (he : e ∈ E i) :
      offered G p e ∧ c (a i)=c e.1.1 := by
    obtain ⟨h,hp,ho,hf,_⟩ := em i e he
    refine ⟨⟨hp,?_,ho,hf⟩,?_⟩
    · rcases h with h|h
      · rw [h];exact dg_pos_of_adj (edge i)
      rw [h];exact dg_pos_of_adj (edge i).symm
    rcases h with h|h
    · rw [h]
    rw [h]
    exact hc' _ _ ⟨(edge i).1,(edge i).2.2⟩ (head_three hc _ (ha i) (dg_pos_of_adj (edge i)))
      (head_three hc _ (hb i) (dg_pos_of_adj (edge i).symm))
  obtain ⟨f,hf,hinj⟩ := assign_blocks E (ticketTag K O) (bank K O p) (fun i => c (a i)) low uniq
    (fun i e he => ticket_issued (em i e he).2.2.1 (em i e he).2.2.2.2)
    (fun i j e f he hf hg => (info i e he).2.trans
      ((together hc hc' (info i e he).1 (info j f hf).1 hg).trans (info j f hf).2.symm))
    (extraSlots G p c) (extra_bound hc ht)
    (by
      intro i e he
      rw [(info i e he).2]
      exact local_bank hc hc' (info i e he).1)
  let J (v : V) := univ.filter fun w => ∃ i, (f i).1 = (w,v)
  have jm (v w) : w ∈ J v ↔ ∃ i, (f i).1 = (w,v) := by simp [J]
  have eq (v w x y : V) (hx : x ∈ J v) (hy : y ∈ J w)
      (hv : 1 ≤ dg K v) (hw : 1 ≤ dg K w)
      (he : key K O v = key K O w) : (x,v)=(y,w) := by
    obtain ⟨i,hi⟩ := (jm _ _).mp hx
    obtain ⟨j,hj⟩ := (jm _ _).mp hy
    have h : i = j := hinj (by
      simp only [ticketTag,hi,hj,ite_eq_right (show dg K v ≠ 0 by omega),
        ite_eq_right (show dg K w ≠ 0 by omega),he])
    exact hi.symm.trans ((congrArg (fun k => (f k).1) h).trans hj)
  refine ⟨J,?_,?_,?_,?_⟩
  · intro v w h
    obtain ⟨i,hi⟩ := (jm v w).mp h
    obtain ⟨_,h1,h2,h3,_⟩ := em i _ (hf i)
    rw [hi] at h1 h2 h3
    have hne : p w ≠ p v := h2.2.1
    change p w = 1 at h1
    have := hc.bits v
    exact ⟨by omega,h2.symm,h3⟩
  · intro v hv
    exact card_le_one.mpr (fun x hx y hy => (Prod.mk.inj (eq _ _ _ _ hx hy hv hv rfl)).1)
  · intro v w h hv hw
    rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    exact h.ne (Prod.mk.inj (eq _ _ _ _ hx hy hv.1.ge hw.1.ge (same_key h hv hw))).2
  have hit (i : I) : (∃ v, a i ∈ J v) ∨ (∃ v, b i ∈ J v) := by
    have h : (f i).1.1 ∈ J (f i).1.2 := (jm _ _).mpr ⟨i,rfl⟩
    rcases (em i _ (hf i)).1 with he|he
    · exact .inl ⟨_,he ▸ h⟩
    exact .inr ⟨_,he ▸ h⟩
  intro v w h hv hc1 hc2
  rcases lt_or_gt_of_ne (idx_inj.ne h.ne) with hlt|hgt
  · exact hit ⟨(v,w),h,hv,hlt,hc1,hc2⟩
  exact (hit ⟨(w,v),h.symm,h.2.1.symm.trans hv,hgt,hc2,hc1⟩).symm

#print axioms allocate
end
end ClackyTLIR.Split
