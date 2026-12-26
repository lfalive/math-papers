import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/- The high-order mixed kernel from RowChecks/RankedMixed.md. -/
set_option maxHeartbeats 1800000
namespace SidonLists.MixedSigns
open Finset
open scoped Classical
noncomputable section

variable {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ)
set_option maxHeartbeats 1400000

def dot (f g : Ω → ℝ) : ℝ := ∑ x ∈ s, w x * (f x * g x)
def avg {ι : Type*} [Fintype ι] (f : ι → Ω → ℝ) (x : Ω) : ℝ :=
  (∑ i, f i x) / Fintype.card ι

lemma symm (f g : Ω → ℝ) : dot s w f g = dot s w g f := by
  unfold dot
  apply sum_congr rfl
  intro i _
  ring

lemma avg_dot {ι : Type*} [Fintype ι] (f : ι → Ω → ℝ) (g : Ω → ℝ) :
    dot s w (avg f) g = (∑ i, dot s w (f i) g) / Fintype.card ι := by
  unfold dot avg
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro x _
  rw [←mul_sum,←sum_mul];ring

lemma dot_avg {ι : Type*} [Fintype ι] (f : Ω → ℝ) (g : ι → Ω → ℝ) :
    dot s w f (avg g) = (∑ i, dot s w f (g i)) / Fintype.card ι := by
  rw [symm,avg_dot]
  congr 1
  exact sum_congr rfl fun _ _ => symm _ _ _ _

lemma upper {ι : Type*} [Fintype ι] [Nonempty ι] (f g : ι → Ω → ℝ)
    {b : ℝ} (h : ∀ i j, dot s w (f i) (g j) ≤ b) :
    dot s w (avg f) (avg g) ≤ b := by
  have hc : 0 < (Fintype.card ι : ℝ) := by positivity
  rw [avg_dot,div_le_iff₀ hc,mul_comm]
  refine le_trans (b:=∑ _i : ι, b) (sum_le_sum ?_) ?_
  · intro i _
    rw [dot_avg,div_le_iff₀ hc,mul_comm]
    refine le_trans (b:=∑ _j : ι, b) (sum_le_sum fun j _ => h i j) ?_
    simp
  simp

lemma diag {n : ℕ} (hn : 0 < n) (f : Fin n → Ω → ℝ) {u v : ℝ}
    (hd : ∀ i, dot s w (f i) (f i) ≤ u)
    (ho : ∀ i j, i ≠ j → dot s w (f i) (f j) ≤ v) :
    dot s w (avg f) (avg f) ≤ (u+((n : ℝ)-1)*v)/n := by
  have hp : 0 < (n : ℝ) := by positivity
  rw [avg_dot,Fintype.card_fin,div_le_div_iff_of_pos_right hp]
  suffices h : ∀ i, dot s w (f i) (avg f) ≤ (u+((n : ℝ)-1)*v)/n by
    apply le_trans (sum_le_sum (s:=univ) fun i _ => h i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (mul_div_cancel₀ _ hp.ne')
  intro i
  rw [dot_avg,Fintype.card_fin,div_le_div_iff_of_pos_right hp]
  have he : (∑ j, dot s w (f i) (f j)) ≤ ∑ j : Fin n, (v + if i=j then u-v else 0) := by
    apply sum_le_sum
    intro j _
    by_cases hij : i=j
    · subst j
      simpa using hd i
    simpa [hij] using ho i j hij
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_ite_eq,
    ite_eq_left (mem_univ _)] at he
  linarith

lemma average_pair (hw : ∀ x ∈ s, 0 ≤ w x) (f : Bool → Ω → ℝ) {u : ℝ}
    (hd : ∀ i, dot s w (f i) (f i) ≤ u) :
    dot s w (avg f) (avg f) ≤ u := by
  apply upper
  intro i j
  have h : 2*dot s w (f i) (f j) ≤ dot s w (f i) (f i) + dot s w (f j) (f j) := by
    unfold dot
    rw [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro x hx
    nlinarith only [mul_nonneg (hw x hx) (sq_nonneg (f i x-f j x))]
  linarith [hd i,hd j]

def kernel (F : Fin 4 → Bool → Fin 3 → Ω → ℝ) : Ω → ℝ :=
  avg fun i => avg fun e => avg (F i e)

/-- Three different shifts in each orientation. The two orientations
need not have the same pointwise value or the same distribution. -/
theorem mixed_square (hw : ∀ x ∈ s, 0 ≤ w x)
    (F : Fin 4 → Bool → Fin 3 → Ω → ℝ) {u v z : ℝ}
    (hd : ∀ i e j, dot s w (F i e j) (F i e j) ≤ u)
    (ho : ∀ i e j k, j ≠ k → dot s w (F i e j) (F i e k) ≤ v)
    (hc : ∀ i i', i ≠ i' → ∀ e e' j k, dot s w (F i e j) (F i' e' k) ≤ z) :
    dot s w (kernel F) (kernel F) ≤ u/12 + v/6 + 3*z/4 := by
  have h (i : Fin 4) (e : Bool) := diag s w (n:=3) (by decide) (F i e) (hd i e) (ho i e)
  have hs (i) := average_pair s w hw (fun e => avg (F i e)) (h i)
  apply le_trans (diag s w (n:=4) (v:=z) (by decide)
    (fun i => avg fun e => avg (F i e)) hs _)
  · norm_num
    linarith
  intro i i' hn
  apply upper
  intro e e'
  exact upper s w _ _ (hc i i' hn e e')

/-- If more than the omitted number of rows have score at most u,
one of them occurs in any remaining batch. -/
theorem eligible {ι : Type*} (S J : Finset ι) (hj : J ⊆ S) (f : ι → ℝ) (u : ℝ)
    (hc : S.card-J.card < (S.filter fun i => f i ≤ u).card) :
    ∃ i ∈ J, f i ≤ u := by
  by_contra! hn
  have sub : (S.filter fun i => f i ≤ u) ⊆ S \ J := by
    intro i hi
    obtain ⟨hs,hl⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨hs,fun h => (hn i h).not_ge hl⟩
  have h := card_le_card sub
  rw [card_sdiff_of_subset hj] at h
  exact (not_lt_of_ge h) hc

#print axioms eligible
#print axioms diag
#print axioms average_pair
#print axioms mixed_square

end
end SidonLists.MixedSigns
