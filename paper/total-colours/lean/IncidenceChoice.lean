import RawBase
import AvoidRows
namespace ClackyTLIR.Choice
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*}

def entry (O : SimpleGraph V) (v : V) (e : Sym2 V) : ℤ :=
  if e ∈ O.incidenceSet v then 1 else 0

def coeff (O : SimpleGraph V) (i : V × V) (e : Sym2 V) : ℤ :=
  entry O i.1 e - entry O i.2 e

def select (O : SimpleGraph V) (x : Sym2 V → Bool) : SimpleGraph V where
  Adj v w := O.Adj v w ∧ x s(v,w) = true
  symm := ⟨fun v w h => ⟨h.1.symm,by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun v h => O.loopless.irrefl v h.1⟩

theorem select_le (O : SimpleGraph V) (x : Sym2 V → Bool) : select O x ≤ O :=
  fun _ _ h => h.1

variable [Fintype V]

theorem value_entry (O : SimpleGraph V) (x : Sym2 V → Bool) (v : V) :
    SignedRows.val (entry O) x v = (dg (select O x) v : ℤ) := by
  classical
  let T := select O x
  have h (e : Sym2 V) : (if x e then entry O v e else 0) =
      if e ∈ T.incidenceFinset v then (1:ℤ) else 0 := by
    induction e using Sym2.ind with
    | _ a b =>
      simp only [entry,mem_incidenceFinset,mk'_mem_incidenceSet_iff]
      have ht : T.Adj a b ↔ O.Adj a b ∧ x s(a,b) = true := Iff.rfl
      simp only [ht]
      cases x s(a,b) <;> simp
  change (∑ e : Sym2 V, if x e then entry O v e else 0) = ↑(dg T v)
  simp_rw [h]
  rw [dg_eq,←card_incidenceFinset_eq_degree,←sum_filter]
  have he : univ.filter (fun e => e ∈ T.incidenceFinset v) = T.incidenceFinset v := by
    ext e; simp
  rw [he,sum_const,nsmul_eq_mul,mul_one]

theorem value_coeff (O : SimpleGraph V) (x : Sym2 V → Bool) (i : V × V) :
    SignedRows.val (coeff O) x i = (dg (select O x) i.1 : ℤ) - dg (select O x) i.2 := by
  rw [←value_entry,←value_entry]
  unfold SignedRows.val
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  cases x e <;> simp [coeff]

theorem enough_coeff (O : SimpleGraph V) (v w : V) (hne : v ≠ w) (hna : ¬O.Adj v w)
    (hdeg : 3 ≤ dg O v + dg O w) : SignedRows.enough (coeff O) (v,w) := by
  classical
  let A := O.incidenceFinset v
  let B := O.incidenceFinset w
  have hd : Disjoint A B := by
    refine Finset.disjoint_left.mpr (fun e he hf => ?_)
    exact hna (O.adj_of_mem_incidenceSet hne (mem_incidenceFinset.mp he)
      (mem_incidenceFinset.mp hf))
  have hcard : 2 < (A ∪ B).card := by
    rw [card_union_of_disjoint hd]
    dsimp [A,B]
    rw [card_incidenceFinset_eq_degree,card_incidenceFinset_eq_degree,←dg_eq,←dg_eq]
    exact hdeg
  have hn (e : Sym2 V) (he : e ∈ A ∪ B) : coeff O (v,w) e ≠ 0 := by
    rcases mem_union.mp he with h|h
    · have h' : e ∉ O.incidenceSet w :=
        fun h' => Finset.disjoint_left.mp hd h (mem_incidenceFinset.mpr h')
      simp [coeff,entry,mem_incidenceFinset.mp h,h']
    · have h' : e ∉ O.incidenceSet v :=
        fun h' => Finset.disjoint_left.mp hd (mem_incidenceFinset.mpr h') h
      simp [coeff,entry,mem_incidenceFinset.mp h,h']
  obtain ⟨e,he,f,hf,g,hg,hef,heg,hfg⟩ := two_lt_card.mp hcard
  exact ⟨e,f,g,hef,heg,hfg,hn e he,hn f hf,hn g hg⟩

#print axioms value_coeff
#print axioms enough_coeff
end
end ClackyTLIR.Choice
