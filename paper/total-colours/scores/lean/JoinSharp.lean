import JoinScheme

namespace FixedTotals.TriangleJoin
open Finset
open scoped Classical
noncomputable section

variable {t : ℕ}

def possible (t K : ℕ) :=
  ∃ r b : Point t → ℕ, Painted (graph t) r b ∧ (∀ u : Low t, r (.inl u) ≤ K) ∧
    ∀ i : Fin t, consecutive r i

theorem cap_iff (ht : 2 ≤ t) (K : ℕ) : possible t K ↔ 2 ≤ K := by
  constructor
  · rintro ⟨r,b,hp,hl,hh⟩
    by_contra! hK
    exact no_consecutive ht (fun u => (hl u).trans (by omega)) hh hp
  intro hK
  let x : Low t ≃ Label t := Fintype.equivOfCardEq (by
    simp [Low,Label,Fintype.card_sum,Fintype.card_prod]
    omega)
  let y : Fin t ≃ Cluster t := Fintype.equivOfCardEq (by
    simp [Cluster,Fintype.card_sum]
    omega)
  have ha := (red_iff (degrees x y ht)).mp ⟨_,distinct x y ht⟩
  exact ⟨_,_,fixedScore_iff.mpr ha,
    fun u => (size_low (x u)).trans hK,fun i => ⟨start (y i),fun j => ⟨j,rfl⟩⟩⟩

#print axioms cap_iff
end
end FixedTotals.TriangleJoin
