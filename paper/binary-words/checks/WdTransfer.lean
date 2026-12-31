import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Transfer avoidance from sparse intersection estimates. The mass
need not sum to one, so an additional boundary event can be included. -/
open Finset
namespace BinaryDictionary
noncomputable section

variable {α Ω : Type} [DecidableEq α] [Fintype Ω]

def measure (w : Ω → ℝ) (X : Ω → Finset α) (s t : Finset α) :=
  ∑ z, if s ⊆ X z ∧ Disjoint t (X z) then w z else 0

theorem peel (w : Ω → ℝ) (X : Ω → Finset α) (s t : Finset α) (i : α) :
    measure w X s (insert i t) = measure w X s t - measure w X (insert i s) t := by
  unfold measure
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases hi : i ∈ X z <;> simp [disjoint_insert_left,insert_subset_iff,hi]

theorem mass_le {w : Ω → ℝ} (hw : ∀ z, 0 ≤ w z) (X : Ω → Finset α) (s t : Finset α) :
    0 ≤ measure w X s t ∧ measure w X s t ≤ measure w X s ∅ := by
  constructor
  · exact sum_nonneg fun z _ => by split; exact hw z; exact le_rfl
  · apply sum_le_sum
    intro z _
    by_cases hs : s ⊆ X z <;> simp [hs]
    split
    · exact le_rfl
    · exact hw z

def error (p : α → ℝ) (ε a : ℝ) (t : Finset α) (d : ℕ) : ℝ :=
  ε * ∏ i ∈ t, (1+p i) + (a⁻¹)^d * ∏ i ∈ t, (1+a*p i)

theorem error_insert {p : α → ℝ} {a : ℝ} (ha : 0<a)
    {t : Finset α} {i : α} (hi : i ∉ t) (ε : ℝ) (d : ℕ) :
    error p ε a (insert i t) (d+1) =
      error p ε a t (d+1) + p i * error p ε a t d := by
  unfold error
  rw [prod_insert hi,prod_insert hi,pow_succ]
  have h := ne_of_gt ha
  field_simp
  ring

omit [DecidableEq α] in
theorem error_ge {p : α → ℝ} (hp : ∀ i, 0 ≤ p i)
    {ε a : ℝ} (he : 0≤ε) (ha : 0<a) (t : Finset α) :
    ε + 1 ≤ error p ε a t 0 := by
  unfold error
  rw [pow_zero,one_mul]
  have hx : 1 ≤ ∏ i ∈ t, (1+p i) :=
    one_le_prod₀ (fun i _ => le_add_of_nonneg_right (hp i))
  have hy : 1 ≤ ∏ i ∈ t, (1+a*p i) :=
    one_le_prod₀ (fun i _ => le_add_of_nonneg_right (mul_nonneg ha.le (hp i)))
  exact add_le_add (le_mul_of_one_le_right he hx) hy

def model (C : ℝ) (p : α → ℝ) (s : Finset α) := C * ∏ i ∈ s, p i

theorem compare {p : α → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    {ε a C : ℝ} (he : 0≤ε) (ha : 0<a) (hc : 0≤C)
    {w : Ω → ℝ} (hw : ∀ z, 0 ≤ w z) {X : Ω → Finset α} {D : ℕ}
    (hs : ∀ s : Finset α, s.card ≤ D →
      |measure w X s ∅ - model C p s| ≤ model C p s * ε)
    (t s : Finset α) (d : ℕ) (hd : s.card+d ≤ D) (ht : Disjoint t s) :
    |measure w X s t - model C p s * ∏ i ∈ t, (1-p i)| ≤
      model C p s * error p ε a t d := by
  have hpos : 0 ≤ model C p s := mul_nonneg hc (prod_nonneg fun i _ => hp i)
  induction t using Finset.induction_on generalizing s d with
  | empty =>
    rw [prod_empty,mul_one]
    refine (hs s (by omega)).trans (mul_le_mul_of_nonneg_left ?_ hpos)
    simp only [error,prod_empty,mul_one]
    exact le_add_of_nonneg_right (by positivity)
  | @insert i t hi ih =>
    cases d with
    | zero =>
      have h0 := mass_le hw X s (insert i t)
      have h1 := (abs_le.mp (hs s (by omega))).2
      have h2 : 0 ≤ ∏ j ∈ insert i t, (1-p j) :=
        prod_nonneg fun j _ => sub_nonneg.mpr (hp' j)
      have h3 : ∏ j ∈ insert i t, (1-p j) ≤ 1 :=
        prod_le_one₀ (fun j _ => sub_nonneg.mpr (hp' j)) (fun j _ => sub_le_self _ (hp j))
      apply le_trans _ (mul_le_mul_of_nonneg_left (error_ge hp he ha (insert i t)) hpos)
      apply abs_le.mpr
      have h4 := mul_nonneg hpos h2
      have h5 := mul_le_mul_of_nonneg_left h3 hpos
      have h6 := mul_nonneg hpos he
      constructor <;> linarith
    | succ d =>
      obtain ⟨his,ht'⟩ := disjoint_insert_left.mp ht
      have h0 := ih s (d+1) hd ht' hpos
      have hm : model C p (insert i s) = model C p s * p i := by
        unfold model
        rw [prod_insert his]
        ring
      have h1 := ih (insert i s) d (by rw [card_insert_of_notMem his]; omega)
        (disjoint_insert_right.mpr ⟨hi,ht'⟩) (by rw [hm]; exact mul_nonneg hpos (hp i))
      rw [hm] at h1
      rw [peel,prod_insert hi,error_insert ha hi]
      generalize ∏ i ∈ t, (1-p i) = q at h0 h1 ⊢
      apply abs_le.mpr
      obtain ⟨hu,hv⟩ := abs_le.mp h0
      obtain ⟨hx,hy⟩ := abs_le.mp h1
      constructor <;> linarith only [hu,hv,hx,hy]

theorem avoid_sparse {p : α → ℝ} (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    {ε a C : ℝ} (he : 0≤ε) (ha : 0<a) (hc : 0≤C)
    {w : Ω → ℝ} (hw : ∀ z, 0 ≤ w z) {X : Ω → Finset α} {D : ℕ}
    (hs : ∀ s : Finset α, s.card ≤ D →
      |measure w X s ∅ - C * ∏ i ∈ s, p i| ≤ (C * ∏ i ∈ s, p i) * ε)
    (t : Finset α) :
    |measure w X ∅ t - C * ∏ i ∈ t, (1-p i)| ≤
      C * (ε * ∏ i ∈ t, (1+p i) + (a⁻¹)^D * ∏ i ∈ t, (1+a*p i)) := by
  simpa only [model,error,prod_empty,mul_one] using
    compare hp hp' he ha hc hw (X:=X) (D:=D) hs t ∅ D (by simp) (by simp)

end
end BinaryDictionary

#print axioms BinaryDictionary.peel
#print axioms BinaryDictionary.mass_le
#print axioms BinaryDictionary.error_insert
#print axioms BinaryDictionary.error_ge
#print axioms BinaryDictionary.compare
#print axioms BinaryDictionary.avoid_sparse
