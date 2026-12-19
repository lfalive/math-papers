import ClusterTag
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open Finset
open scoped Classical
noncomputable section
namespace ClusterLabel

variable {p : ℕ} [Fact p.Prime] {f : Quad p}
variable {x y u v d e : ZMod p}

/-- Distinct row tags have distinct values at a permitted slope. -/
theorem separate (h : x ≠ y) (hn : f.a*(x+y)+f.b ≠ 0) : val f x ≠ val f y := by
  intro he
  apply mul_ne_zero (sub_ne_zero.mpr h) hn
  unfold val at he
  linear_combination he

/-- One difference of tags together with one difference of values. -/
lemma diff_diff (hp : 2 < p) (ha : f.a ≠ 0) (h : x ≠ y)
    (hs : x-y = u-v) (he : val f x - val f y = val f u - val f v) :
    x = u := by
  have hu : v = u-x+y := by linear_combination hs
  rw [hu] at he
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show 2*f.a*(x-y)*(x-u) = 0 from ?_)).resolve_left
    (mul_ne_zero (mul_ne_zero (JointWindows.two_ne_zero hp) ha) (sub_ne_zero.mpr h))
  unfold val at he
  linear_combination he

/-- One sum of tags together with one difference of values. -/
lemma sum_diff (hp : 2 < p) (hn : f.a*(x+y)+f.b ≠ 0)
    (hs : x+y = u+v) (he : val f x - val f y = val f u - val f v) :
    x = u := by
  have hu : v = x+y-u := by linear_combination -hs
  rw [hu] at he
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show 2*(f.a*(x+y)+f.b)*(x-u) = 0 from ?_)).resolve_left
    (mul_ne_zero (JointWindows.two_ne_zero hp) hn)
  unfold val at he
  linear_combination he

/-- If the values are added, either centre relation leaves a quadratic
in the first tag. Its two solutions add to the same constant. -/
lemma diff_sum (hp : 2 < p)
    (hs : x-y = u-v) (he : val f x + val f y = val f u + val f v) :
    x = u ∨ f.a*(y+u)+f.b = 0 := by
  have hu : v = u-x+y := by linear_combination hs
  rw [hu] at he
  have hw : 2*((x-u)*(f.a*(y+u)+f.b)) = 0 := by
    unfold val at he
    linear_combination he
  have ht := mul_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left (JointWindows.two_ne_zero hp))
  simpa [sub_eq_zero] using ht

lemma sum_sum (hp : 2 < p) (ha : f.a ≠ 0)
    (hs : x+y = u+v) (he : val f x + val f y = val f u + val f v) :
    x = u ∨ x = v := by
  have hu : v = x+y-u := by linear_combination -hs
  rw [hu] at he
  have hw : 2*f.a*((x-u)*(y-u)) = 0 := by
    unfold val at he
    linear_combination -he
  have ht := mul_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left
    (mul_ne_zero (JointWindows.two_ne_zero hp) ha))
  rcases ht with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  · rw [hu,sub_eq_zero.mp h];right;ring

/-- Once a signed sum of the centres and a signed sum of the tags are
fixed, the possible first coordinates belong to a set of size at most two. -/
def op (s : Bool) (x y : ZMod p) := if s then x+y else x-y

theorem pair_bound (hp : 2 < p) (ha : f.a ≠ 0) (s t : Bool)
    (S : Finset (ZMod p)) (Y : ZMod p → ZMod p)
    (hx : ∀ x ∈ S, x ≠ Y x) (hn : ∀ x ∈ S, f.a*(x+Y x)+f.b ≠ 0)
    (hs : ∀ x ∈ S, op s x (Y x) = d)
    (ht : ∀ x ∈ S, op t (val f x) (val f (Y x)) = e) :
    S.card ≤ 2 := by
  rcases S.eq_empty_or_nonempty with h|⟨x,hx'⟩
  · simp [h]
  have hh : ∀ u ∈ S, ∀ v ∈ S, x ≠ u → x ≠ v → u = v := by
    intro u hu v hv hxu hxv
    have h₁ := (hs x hx').trans (hs u hu).symm
    have h₂ := (ht x hx').trans (ht u hu).symm
    have h₃ := (hs x hx').trans (hs v hv).symm
    have h₄ := (ht x hx').trans (ht v hv).symm
    cases s <;> cases t <;> simp only [op,Bool.false_eq_true,ite_false,ite_true] at h₁ h₂ h₃ h₄
    · exact (hxu (diff_diff hp ha (hx x hx') h₁ h₂)).elim
    · have hu' := (diff_sum hp h₁ h₂).resolve_left hxu
      have hv' := (diff_sum hp h₃ h₄).resolve_left hxv
      exact add_left_cancel (mul_left_cancel₀ ha (add_right_cancel (hu'.trans hv'.symm)))
    · exact (hxu (sum_diff hp (hn x hx') h₁ h₂)).elim
    · have hu' := (sum_sum hp ha h₁ h₂).resolve_left hxu
      have hv' := (sum_sum hp ha h₃ h₄).resolve_left hxv
      rw [← hu'] at h₁
      rw [← hv'] at h₃
      exact add_right_cancel (h₁.symm.trans h₃)
  have hc : (S.erase x).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    exact hh u (mem_erase.mp hu).2 v (mem_erase.mp hv).2
      (mem_erase.mp hu).1.symm (mem_erase.mp hv).1.symm
  rw [card_erase_of_mem hx'] at hc
  omega

end ClusterLabel
