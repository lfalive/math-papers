import ScoreAssign
namespace FixedTotals
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 1700000

abbrev Mat (V : Type*) := V → V → Prop
def row (A : Mat V) (v : V) := (univ.filter (A v)).card
def col (A : Mat V) (v : V) := row (flip A) v
def tick (a : Prop) := if a then 1 else (0:ℕ)
def area (A : Mat V) (S T : Finset V) : ℕ :=
  ∑ i ∈ S, ∑ j ∈ T, tick (A i j)
def Cuts (A : Mat V) (c : V → ℕ) := ∀ S T : Finset V,
  ∑ i ∈ S, c i ≤ ∑ j ∈ T, c j + area A S Tᶜ
def Paired (A : Mat V) := ∀ ⦃i j⦄, A i j → A j i
def Fits (A D : Mat V) (c : V → ℕ) :=
  (∀ ⦃i j⦄, D i j → A i j) ∧ row D = c ∧ col D = c

lemma row_eq (A : Mat V) (v : V) : row A v = ∑ j, tick (A v j) := by
  simp [row,tick,sum_boole]

lemma col_eq (A : Mat V) (v : V) : col A v = ∑ i, tick (A i v) := by
  rw [col,row_eq]
  rfl

lemma totals (D : Mat V) : ∑ i, row D i = ∑ i, col D i := by
  simp only [row_eq,col_eq]
  exact sum_comm

section
omit [Fintype V]
lemma area_card (A : Mat V) (S T : Finset V) :
    area A S T = ((S ×ˢ T).filter (fun p => A p.1 p.2)).card := by
  rw [area,←sum_product']
  simp [tick,sum_boole]

lemma area_swap (A : Mat V) (hA : Paired A) (S T : Finset V) :
    area A S T = area A T S := by
  unfold area
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show A j i = A i j from propext ⟨fun h => hA h,fun h => hA h⟩]

lemma area_left {A : Mat V} {S U : Finset V} (T : Finset V) (h : Disjoint S U) :
    area A (S ∪ U) T = area A S T + area A U T := sum_union h

lemma area_right {A : Mat V} (S : Finset V) {T U : Finset V} (h : Disjoint T U) :
    area A S (T ∪ U) = area A S T + area A S U := by
  simp only [area,sum_union h,sum_add_distrib]

lemma area_mono {A B : Mat V} {S S' T T' : Finset V} (hA : ∀ ⦃i j⦄, A i j → B i j)
    (hs : S ⊆ S') (ht : T ⊆ T') : area A S T ≤ area B S' T' := by
  rw [area_card,area_card]
  apply card_le_card
  intro p hp
  obtain ⟨h,k⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨product_subset_product hs ht h,hA k⟩

end
lemma fits_cut {A D : Mat V} {c : V → ℕ} (h : Fits A D c) : Cuts A c := by
  intro S T
  have hm := area_mono h.1 (Subset.refl S) (Subset.refl Tᶜ)
  have hn : area D S T ≤ area D univ T :=
    area_mono (fun _ _ x => x) (subset_univ S) (Subset.refl T)
  have hs : area D S T + area D S Tᶜ = ∑ i ∈ S, c i := by
    rw [←area_right S disjoint_compl_right,sup_compl_eq_top,←h.2.1]
    simp only [area,row_eq]
    rfl
  have ht : area D univ T = ∑ i ∈ T, c i := by
    rw [←h.2.2,area,sum_comm]
    simp only [col_eq]
  omega

#print axioms fits_cut
end
end FixedTotals
