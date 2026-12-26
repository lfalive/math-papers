import IncidenceChoice
namespace ClackyTLIR.Choice
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*}

def touch (i : V × V) (v : V) : Prop := v = i.1 ∨ v = i.2

theorem active {O : SimpleGraph V} {i : V × V} {e : Sym2 V}
    (h : coeff O i e ≠ 0) : ∃ v, v ∈ e ∧ touch i v := by
  by_cases h1 : e ∈ O.incidenceSet i.1
  · exact ⟨i.1,h1.2,.inl rfl⟩
  by_cases h2 : e ∈ O.incidenceSet i.2
  · exact ⟨i.2,h2.2,.inr rfl⟩
  exact False.elim (h (by simp [coeff,entry,h1,h2]))

theorem sparse_coeff (O : SimpleGraph V) (S : Finset (V × V))
    (h : ∀ i ∈ S, ∀ j ∈ S, ∀ v, touch i v → touch j v → i = j) :
    SignedRows.sparse (coeff O) S := by
  intro i hi j hj k hk e hi' hj' hk'
  obtain ⟨x,hx,hi''⟩ := active hi'
  obtain ⟨y,hy,hj''⟩ := active hj'
  obtain ⟨z,hz,hk''⟩ := active hk'
  have hor : x = y ∨ x = z ∨ y = z := by
    clear hi' hj' hk'
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mem_iff] at hx hy hz
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;> simp
  rcases hor with rfl|rfl|rfl
  · exact .inl (h i hi j hj _ hi'' hj'')
  · exact .inr (.inl (h i hi k hk _ hi'' hk''))
  · exact .inr (.inr (h j hj k hk _ hj'' hk''))

variable [Fintype V]

theorem row_unique (K : SimpleGraph V) (hm : ∀ v, dg K v ≤ 1)
    (f : V → ℕ) (i j : V × V) (hi : K.Adj i.1 i.2) (hj : K.Adj j.1 j.2)
    (hi' : f i.1 < f i.2) (hj' : f j.1 < f j.2)
    (v : V) (ht : touch i v) (hu : touch j v) : i = j := by
  classical
  have un (x y z : V) (hxy : K.Adj x y) (hxz : K.Adj x z) : y = z := by
    have hh := hm x
    rw [dg_eq,←card_neighborFinset_eq_degree] at hh
    exact card_le_one.mp hh y ((K.mem_neighborFinset x y).mpr hxy)
      z ((K.mem_neighborFinset x z).mpr hxz)
  rcases ht with ht|ht <;> rcases hu with hu|hu
  · have e := ht.symm.trans hu
    exact Prod.ext e (un _ _ _ (e ▸ hi) hj)
  · have e := ht.symm.trans hu
    have e' := un _ _ _ (show K.Adj j.2 i.2 from e ▸ hi) hj.symm
    rw [e,e'] at hi'
    exact False.elim (not_lt_of_ge hj'.le hi')
  · have e := ht.symm.trans hu
    have e' := un _ _ _ (show K.Adj j.1 i.1 from e ▸ hi.symm) hj
    rw [e,e'] at hi'
    exact False.elim (not_lt_of_ge hj'.le hi')
  · have e := ht.symm.trans hu
    exact Prod.ext (un _ _ _ (e ▸ hi.symm) hj.symm) e

/-- Prescribed offsets on a matching. The same variable edge can
contribute at two different constraints. No separate reservoir or
external vertex is required. -/
theorem matching_choice_extra (K O : SimpleGraph V) (offset : V → ℤ)
    (hm : ∀ v, dg K v ≤ 1)
    (hd : ∀ v w, K.Adj v w → ¬O.Adj v w)
    (hc : ∀ v w, K.Adj v w → 3 ≤ dg O v + dg O w ∨
      ∃ z, O.Adj v z ∧ dg K z = 0) :
    ∃ T : SimpleGraph V, T ≤ O ∧ ∀ v w, K.Adj v w →
      offset v + 2*(dg T v : ℤ) ≠ offset w + 2*(dg T w : ℤ) := by
  classical
  let f (v : V) := (Fintype.equivFin V v).val
  have hinj : Function.Injective f := fun _ _ he => (Fintype.equivFin V).injective (Fin.ext he)
  let S := univ.filter (fun i : V × V => K.Adj i.1 i.2 ∧ f i.1 < f i.2)
  have hs (i : V × V) : i ∈ S ↔ K.Adj i.1 i.2 ∧ f i.1 < f i.2 := by simp [S]
  have hsp : SignedRows.sparse (coeff O) S := by
    apply sparse_coeff
    intro i hi j hj
    exact row_unique K hm f i j ((hs i).mp hi).1 ((hs j).mp hj).1
      ((hs i).mp hi).2 ((hs j).mp hj).2
  have hen (i : V × V) (hi : i ∈ S) :
      SignedRows.enough (coeff O) i ∨ SignedRows.privateAt (coeff O) S i := by
    have h := ((hs i).mp hi).1
    rcases hc _ _ h with hbig|⟨z,hz,hclean⟩
    · exact Or.inl (enough_coeff O _ _ h.ne (hd _ _ h) hbig)
    right
    have hne : i.2 ≠ z := fun h' => hd _ _ h (by rwa [h'])
    refine ⟨s(i.1,z),?_,?_⟩
    · simp [coeff,entry,mk'_mem_incidenceSet_iff,hz,h.ne.symm,hne]
    intro j hj hij
    by_contra hj'
    obtain ⟨v,hv,ht⟩ := active hj'
    rcases Sym2.mem_iff.mp hv with rfl|rfl
    · exact hij (row_unique K hm f i j h ((hs j).mp hj).1 ((hs i).mp hi).2
        ((hs j).mp hj).2 _ (.inl rfl) ht)
    · have hja := ((hs j).mp hj).1
      rw [dg_eq,←card_neighborFinset_eq_degree] at hclean
      have hzero := card_eq_zero.mp hclean
      rcases ht with ht|ht
      · have hm' := (K.mem_neighborFinset _ _).mpr hja
        rw [←ht,hzero] at hm'
        exact notMem_empty _ hm'
      · have hm' := (K.mem_neighborFinset _ _).mpr hja.symm
        rw [←ht,hzero] at hm'
        exact notMem_empty _ hm'
  let b (i : V × V) := (offset i.2-offset i.1)/2
  obtain ⟨x,hx⟩ := SignedRows.avoid_private _ b _ hsp hen
  have hne (v w : V) (h : K.Adj v w) (hlt : f v < f w) :
      offset v + 2*(dg (select O x) v : ℤ) ≠ offset w + 2*(dg (select O x) w : ℤ) := by
    have hh := hx (v,w) ((hs _).mpr ⟨h,hlt⟩)
    rw [value_coeff] at hh
    dsimp [b] at hh
    omega
  refine ⟨select O x,select_le _ _,?_⟩
  intro v w h
  rcases lt_or_gt_of_ne (hinj.ne h.ne) with hl|hl
  · exact hne v w h hl
  · exact (hne w v h.symm hl).symm

theorem matching_choice (K O : SimpleGraph V) (offset : V → ℤ)
    (hm : ∀ v, dg K v ≤ 1)
    (hd : ∀ v w, K.Adj v w → ¬O.Adj v w)
    (hc : ∀ v w, K.Adj v w → 3 ≤ dg O v + dg O w) :
    ∃ T : SimpleGraph V, T ≤ O ∧ ∀ v w, K.Adj v w →
      offset v + 2*(dg T v : ℤ) ≠ offset w + 2*(dg T w : ℤ) :=
  matching_choice_extra K O offset hm hd fun v w h => .inl (hc v w h)

#print axioms matching_choice_extra
#print axioms sparse_coeff
#print axioms matching_choice
end
end ClackyTLIR.Choice
