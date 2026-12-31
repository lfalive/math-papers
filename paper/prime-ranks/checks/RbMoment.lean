import RbPacking
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Bounds for exceptional targets via a falling factorial moment of
the matching number. One need only bound simultaneous hits on 2r
distinct labels, without assumptions on overlapping edge families. -/
open Finset
namespace RankSpacing
open scoped Classical
noncomputable section

def bad (N : Finset ℕ) (A : ℕ → Finset ℕ) (E : Edges) (s : ℕ) :=
  N.filter fun n => hit E (A n) s

def row (E : Edges) (r : ℕ) (X : Finset ℕ) :=
  (E.powersetCard r).filter (fun T => packing T ∧ awake X T)

def active (N : Finset ℕ) (A : ℕ → Finset ℕ) (U : Finset ℕ) :=
  N.filter fun n => U ⊆ A n

variable {E : Edges} {N : Finset ℕ} {A : ℕ → Finset ℕ} {s r W : ℕ}

theorem row_lower {X : Finset ℕ} (h : hit E X s) (r : ℕ) :
    s.choose r ≤ (row E r X).card := by
  obtain ⟨M,hm,hp,ha,hs⟩ := h
  apply (Nat.choose_le_choose r hs).trans
  rw [←card_powersetCard]
  apply card_le_card
  intro t ht
  obtain ⟨h1,h2⟩ := mem_powersetCard.mp ht
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Subset.trans h1 hm,h2⟩,
    fun S hS => hp S (Subset.trans hS h1),Subset.trans (verts_mono h1) ha⟩

theorem column_upper (hw : ∀ U ⊆ verts E, U.card = 2*r → (active N A U).card ≤ W)
    {T : Edges} (ht : T ∈ E.powersetCard r) :
    ((bad N A E s).filter fun n => packing T ∧ awake (A n) T).card ≤ W := by
  by_cases hp : packing T
  · obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    apply le_trans _ (hw (verts T) (verts_mono hs) (by rw [hp T (Subset.refl _),hc]))
    apply card_le_card
    intro n hn
    obtain ⟨hb,_,ha⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(mem_filter.mp hb).1,ha⟩
  · simp [hp]

theorem matching_moment (hw : ∀ U ⊆ verts E, U.card = 2*r → (active N A U).card ≤ W) :
    (bad N A E s).card * s.choose r ≤ E.card.choose r * W := by
  have h1 : (bad N A E s).card * s.choose r ≤
      ∑ n ∈ bad N A E s, (row E r (A n)).card := by
    rw [←Nat.nsmul_eq_mul,←sum_const]
    exact sum_le_sum (fun n hn => row_lower (mem_filter.mp hn).2 r)
  apply h1.trans
  simp only [row,card_filter]
  rw [sum_comm,←card_powersetCard,←Nat.nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro T ht
  have h := column_upper (s:=s) hw ht
  simp only [card_filter] at h
  exact h

theorem graph_clean (hE : ∀ e∈E, e.1≠e.2)
    (hw : ∀ U ⊆ verts E, U.card = 2*r → (active N A U).card ≤ W) (s : ℕ) :
    ∃ D ⊆ N, D.card*s.choose r ≤ E.card.choose r*W ∧
      ∀ n ∈ N, n∉D → ∃ Z ⊆ A n, Z.card < 2*s ∧
        ∀ x ∈ A n, ∀ y ∈ A n, (x,y)∈E → x∈Z ∨ y∈Z := by
  refine ⟨_,filter_subset _ _,matching_moment hw,?_⟩
  intro n hn hd
  exact cover_small hE (fun h => hd (mem_filter.mpr ⟨hn,h⟩))

end
end RankSpacing

#print axioms RankSpacing.row_lower
#print axioms RankSpacing.column_upper
#print axioms RankSpacing.matching_moment
#print axioms RankSpacing.graph_clean
