import AnchorLocal389

/-! The energy bound for a chosen class of movable components. -/
open Finset
namespace WoW389.Anchor
noncomputable section
open Pri Pri.Arith

theorem fee_bound {z s l : ℕ} (hz : z ≤ 3) (hs : 0 < s ∨ 2 ≤ l)
    (hu : s+2*(l-1) ≤ 18) :
    (S:ℝ)*charge 160 T (dist z) (height z) s l ≤ debit z s l := by
  have e := verified hu
  have h : s+2*(l-1) ≠ 0 := by omega
  simp only [audit,h,↓reduceIte,Bool.and_eq_true] at e
  have he := of_decide_eq_true (all_ok e.2 z (by omega))
  have hc := fee_checked (W := weights z) (l := l) (s := s) rfl rfl e.1
    (height z) (dist z) (fun _ => rfl)
  apply le_of_mul_le_mul_left _ Mpos
  rw [mul_left_comm,← mul_assoc]
  have hd : debit z s (l-1+1) = debit z s l := by simp [debit]
  rw [hd] at he
  exact hc.trans (by exact_mod_cast he)

theorem group_bound {A : Type} (F : Finset A) (s l : A → ℕ) {z : ℕ} (hz : z ≤ 3)
    (hu : ∀ v ∈ F, s v+2*(l v-1) ≤ 18) :
    (goal z:ℝ) - ∑ v ∈ F, (debit z (s v) (l v):ℝ) ≤
      S * ∑ t : Fin (160*T), step (160*T) (height z) t.val *
        ∏ v ∈ F, gain (s v) (l v) (top t) := by
  by_cases hs : ∀ v ∈ F, 0 < s v ∨ 2 ≤ l v
  · have hn : ∀ h j, 0 ≤ dist z h j := by intro h j; unfold dist; positivity
    have b := height_bounds z
    have e := blocks F (fun _ => height z) s l b.1 (b.2.trans (by decide))
      hs (by decide : 0 < 160) (show 0 < T by decide) hn (fun _ _ _ _ => le_rfl)
    have hb := (div_le_iff₀' Spos).mp (enough hz)
    have hq := mul_le_mul_of_nonneg_left e Spos.le
    rw [mul_sub,mul_sum] at hq
    exact (sub_le_sub hb (sum_le_sum fun v hv => fee_bound hz (hs v hv) (hu v hv))).trans hq
  · push Not at hs
    obtain ⟨v,hv,h1,h2⟩ := hs
    have e := verified (hu v hv)
    have h3 : s v+2*(l v-1) = 0 := by omega
    simp only [audit,h3,↓reduceIte] at e
    have h4 := of_decide_eq_true (all_ok e z (by omega))
    have hd : debit z (s v) (l v-1+1) = debit z (s v) (l v) := by simp [debit]
    rw [hd] at h4
    have hc := h4.trans (single_le_sum (f := fun x => debit z (s x) (l x))
      (fun _ _ => Nat.zero_le _) hv)
    exact le_trans (sub_nonpos.mpr (by exact_mod_cast hc))
      (mul_nonneg Spos.le (sum_nonneg fun t _ => unit_nn F s l _ _ t.val t.isLt))

variable {U V : Type} [DecidableEq U] (c : U → ℕ) (R : V → Row U) (F : Finset V)

def toll (v : V) (u : U) := debit (c u) ((R v).s u) ((R v).l u)
def pay (v : V) := ∑ u ∈ (R v).scope, toll c R v u
def debt (u : U) := ∑ v ∈ touch R F u, toll c R v u

def Bound (r : Row U) := ∀ u ∈ r.scope, r.s u+2*(r.l u-1) ≤ 18

theorem sum_debt (A : Finset U) : ∑ u ∈ A, debt c R F u ≤ ∑ v ∈ F, pay c R v := by
  simp only [debt,touch,pay,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ => Nat.zero_le _)

abbrev H (c : U → ℕ) := fun u => height (c u)
abbrev N := 160*T
instance : NeZero N := ⟨by decide⟩

theorem one_gain [Fintype U]
    (hok : ∀ v ∈ F, (R v).SizeOK (H c)) (hr : ∀ v ∈ F, Bound (R v))
    (u : U) (hz : c u ≤ 3) :
    (goal (c u):ℝ) - debt c R F u ≤ S * (depth (H c) N).av (fun x => ind (Safe R F u x)) := by
  have hu : ∀ v ∈ touch R F u, (R v).s u+2*((R v).l u-1) ≤ 18 := by
    intro v hv
    obtain ⟨h1,h2⟩ := mem_filter.mp hv
    exact hr v h1 u h2
  let f := fun (t : Fin N) (x : Draw U N) => ind (∀ v ∈ touch R F u, (R v).Ready u t x)
  have he : ∀ t x p, f t (Function.update x u p) = f t x := by
    intro t x p
    apply ind_congr
    simp only [Row.stable]
  change _ ≤ S * (depth (H c) N).av (fun x => f (x u) x)
  rw [Law.condition _ u f he,debt,Nat.cast_sum]
  refine (group_bound (touch R F u) (fun v => (R v).s u)
    (fun v => (R v).l u) hz hu).trans (mul_le_mul_of_nonneg_left ?_ Spos.le)
  refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (step_nn _ _ _)
  refine le_trans ?_ ((depth (H c) N).assoc_many _ (fun v => (R v).Ready u t)
    fun v _ => (R v).ready_mono u t)
  exact prod_le_prod₀ (fun _ _ => gain_nn _ _ (top_mem t).1 (top_mem t).2)
    (fun v hv => (R v).success (hok v (mem_filter.mp hv).1) u t)

theorem assign [Fintype U] {A : Finset U}
    (hok : ∀ v ∈ F, (R v).SizeOK (H c)) (hr : ∀ v ∈ F, Bound (R v))
    (h0 : ∀ v ∈ F, (R v).Enough ∅) (hA : ∀ u ∈ A, c u ≤ 3) :
    ∃ W ⊆ A, (∀ v ∈ F, (R v).Enough W) ∧
      ∑ u ∈ A, goal (c u) ≤ S*W.card + ∑ v ∈ F, pay c R v := by
  let W := fun x : Draw U N => A.filter fun u => Safe R F u x
  have e : ∀ x, ((W x).card : ℝ) = ∑ u ∈ A, ind (Safe R F u x) :=
    fun x => (ind_sum A _).symm
  have h : (↑(∑ u ∈ A, goal (c u)):ℝ) - ↑(∑ v ∈ F, pay c R v) ≤
      S * (depth (H c) N).av (fun x => ((W x).card : ℝ)) := by
    simp_rw [e]
    rw [Law.av_sum _ A (fun u x => ind (Safe R F u x)),mul_sum]
    refine (sub_le_sub_left (Nat.cast_le.mpr (sum_debt c R F A)) _).trans ?_
    rw [Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
    exact sum_le_sum fun u hu => one_gain c R F hok hr u (hA u hu)
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun x => ((W x).card : ℝ)) univ_nonempty
  refine ⟨W x,filter_subset _ _,?_,?_⟩
  · intro v hv
    apply (R v).suffice _ x (h0 v hv)
    intro u hu hr
    exact (mem_filter.mp hu).2 _ (mem_filter.mpr ⟨hv,hr⟩)
  · have h' := (depth (H c) N).av_mono (f := fun y => ((W y).card : ℝ))
      (g := fun _ => ((W x).card : ℝ)) fun y => hx y (mem_univ y)
    rw [Law.av_const] at h'
    have he := h.trans (mul_le_mul_of_nonneg_left h' Spos.le)
    exact_mod_cast (sub_le_iff_le_add.mp he)

#print axioms assign
end
end WoW389.Anchor
