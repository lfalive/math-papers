import Mathlib

/- Local insertion estimates for a finite family of weighted constraints.
   D g S is the normalized count for the specification g on positions S.
   The reduction hypothesis records a single deletion of all edges at i.
   The ratio required of the other subproblems is derived by induction. -/
namespace SymbolInsertion
open Finset
variable {V G : Type*} [DecidableEq V]
variable {D : G → Finset V → ℝ} {lo hi : ℕ → ℝ} {r E : ℝ}

def Bounds (D : G → Finset V → ℝ) (lo hi : ℕ → ℝ) (r E : ℝ)
    (g : G) (U : Finset V) (i : V) : Prop :=
  (lo U.card - E * r) * D g (U.erase i) ≤ D g U ∧
    D g U ≤ (hi U.card + E * r) * D g (U.erase i)

def Star (D : G → Finset V → ℝ) (lo hi : ℕ → ℝ) (r E : ℝ) (s : ℕ) : Prop :=
  ∀ (U : Finset V), U.card ≤ s → ∀ (g : G) (i : V), i ∈ U →
    0 < D g (U.erase i) →
    (∀ (g' : G), D g' (U.erase i) = D g (U.erase i) →
      ∀ j ∈ U, j ≠ i → D g' (U.erase j) ≤ r^2 * D g (U.erase i)) →
    Bounds D lo hi r E g U i

theorem insertion {s : ℕ} (zero : ∀ g, D g ∅ = 1)
    (star : Star D lo hi r E s)
    (floor : ∀ t, 1 ≤ t → t ≤ s → E * r < lo t)
    (spread : ∀ t, 1 ≤ t → t ≤ s → hi t + E * r ≤ r^2 * (lo t - E * r))
    (U : Finset V) (size : U.card ≤ s) (g : G) :
    0 < D g U ∧ ∀ i ∈ U, Bounds D lo hi r E g U i := by
  induction U using Finset.strongInductionOn generalizing g with
  | _ U ih =>
    by_cases hu : U = ∅
    · subst U
      simp [zero]
    have hn : U.Nonempty := nonempty_iff_ne_empty.mpr hu
    have bound (i : V) (hiU : i ∈ U) : Bounds D lo hi r E g U i := by
      have ui := erase_ssubset hiU
      have si : (U.erase i).card ≤ s := (card_le_card ui.1).trans size
      apply star U size g i hiU (ih _ ui si g).1
      intro g' hchange j hjU hji
      have uj := erase_ssubset hjU
      have sj : (U.erase j).card ≤ s := (card_le_card uj.1).trans size
      have hi' : i ∈ U.erase j := mem_erase.mpr ⟨Ne.symm hji,hiU⟩
      have hj' : j ∈ U.erase i := mem_erase.mpr ⟨hji,hjU⟩
      have a := ((ih _ uj sj g').2 i hi').2
      have b := ((ih _ ui si g').2 j hj').1
      have eq : (U.erase j).card = (U.erase i).card := by
        rw [card_erase_of_mem hjU,card_erase_of_mem hiU]
      rw [erase_right_comm,eq] at a
      have small := erase_ssubset hj'
      have pos := (ih _ (ssubset_trans small ui)
        ((card_le_card small.1).trans si) g').1
      have v := spread _ (card_pos.mpr ⟨j,hj'⟩) si
      rw [← hchange]
      exact a.trans ((mul_le_mul_of_nonneg_right v pos.le).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left b (sq_nonneg _)))
    refine ⟨?_,bound⟩
    obtain ⟨i,h⟩ := hn
    have ui := erase_ssubset h
    have pos := (ih _ ui ((card_le_card ui.1).trans size) g).1
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr (floor _ (card_pos.mpr ⟨i,h⟩) size))
      pos) (bound i h).1

theorem mixed_constants {δ b r l u : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hl : δ ≤ l) (hu : u ≤ 1) (hs : 4 * b * r ≤ δ / 2)
    (hr : 4 ≤ r^2 * δ) :
    2 * b * r < l ∧ u + 2 * b * r ≤ r^2 * (l - 2 * b * r) := by
  have hh : δ / 2 ≤ l - 2 * b * r := by linarith
  have h := mul_le_mul_of_nonneg_left hh (sq_nonneg r)
  constructor <;> linarith

theorem common_constants {b u : ℝ} (hu : 0 < u) (hs : 12*b ≤ u) :
    2*b*2 < u ∧ u + 2*b*2 ≤ (2:ℝ)^2 * (u - 2*b*2) := by
  constructor <;> linarith

theorem geometric_chain (F a : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (n : ℕ) (endpos : 0 ≤ a n)
    (drops : ∀ j < n, 4 * a (j+1) ≤ 3 * a j)
    (cost : ∀ j < n, |F j - F (j+1)| ≤ K * a j) :
    |F 0 - F n| ≤ 4 * K * a 0 := by
  have walk (t : ℕ) (ht : t ≤ n) : |F 0 - F t| ≤ 4 * K * (a 0 - a t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have h := add_le_add (ih (by omega)) (cost t ht)
      have h' := mul_le_mul_of_nonneg_left (drops t ht) hK
      exact (abs_sub_le (F 0) (F t) (F (t+1))).trans (h.trans (by linarith))
  exact (walk n le_rfl).trans (by nlinarith)

theorem one_edge {x y c a d r : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (edge : (x-y)^2 ≤ c^2 * a * d) (ratio : d ≤ r^2 * a) :
    |x-y| ≤ c*r*a := by
  have e := edge.trans (mul_le_mul_of_nonneg_left ratio
    (mul_nonneg (sq_nonneg c) ha))
  have e' : |x-y|^2 ≤ (c*r*a)^2 := by
    rw [sq_abs]
    exact e.trans (le_of_eq (by ring))
  exact le_of_sq_le_sq e' (by positivity)

#print axioms one_edge
#print axioms geometric_chain
#print axioms insertion
#print axioms mixed_constants
#print axioms common_constants
end SymbolInsertion
