import ClusterPairs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open scoped Classical
noncomputable section
namespace Rolling

open ClusterLabel

variable {p : ℕ} [Fact p.Prime] {f g : Quad p}
variable {x y u v : ZMod p}

/-- The three integer components of the signed discrepancy are separated
without a carry, even with repetitions. -/
theorem unpack {D F B R : ℤ} (hb : |B| ≤ 4) (hr : |R| ≤ 4)
    (hd : D = 32*F + 6*B + R) (hz : D = 0) : F = 0 ∧ B = 0 ∧ R = 0 := by
  rw [abs_le] at hb hr
  have h : F = 0 := by by_cases h : F = 0 <;> omega
  omega

/-- The two lower digits distinguish consecutive blocks. -/
theorem block_digit {F G i j r s : ℤ} (hi : 0 ≤ i ∧ i ≤ 1)
    (hj : 0 ≤ j ∧ j ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1)
    (he : 32*F+6*i+r = 32*G+6*j+s) : F = G ∧ i = j ∧ r = s := by
  omega

def slope (f : Quad p) (x u : ZMod p) := f.a*(x+u)+f.b

lemma divided_val (f : Quad p) (x u : ZMod p) :
    val f x - val f u = (x-u)*slope f x u := by
  unfold val slope
  ring

/-- The two blocks use different polynomials. All four combinations of
a sum or difference in the row and in the value are allowed. -/
theorem cross_pair (s t : Bool) (hn : slope f x u ≠ slope g y v)
    (hm : slope f x u ≠ -slope g y v)
    (hs : op s x y = op s u v)
    (he : op t (val f x) (val g y) = op t (val f u) (val g v)) :
    x = u ∧ y = v := by
  have hx : x = u := by
    have hf := divided_val f x u
    have hg := divided_val g y v
    apply sub_eq_zero.mp
    cases s <;> cases t <;>
      simp only [op, Bool.false_eq_true, ite_false, ite_true] at hs he
    · apply (mul_eq_zero.mp (show (x-u)*(slope f x u-slope g y v) = 0 from ?_)).resolve_right
        (sub_ne_zero.mpr hn)
      linear_combination he - hf + hg - slope g y v * hs
    · apply (mul_eq_zero.mp (show (x-u)*(slope f x u- -slope g y v) = 0 from ?_)).resolve_right
        (sub_ne_zero.mpr hm)
      linear_combination he - hf - hg + slope g y v * hs
    · apply (mul_eq_zero.mp (show (x-u)*(slope f x u- -slope g y v) = 0 from ?_)).resolve_right
        (sub_ne_zero.mpr hm)
      linear_combination he - hf + hg + slope g y v * hs
    · apply (mul_eq_zero.mp (show (x-u)*(slope f x u-slope g y v) = 0 from ?_)).resolve_right
        (sub_ne_zero.mpr hn)
      linear_combination he - hf - hg - slope g y v * hs
  refine ⟨hx, ?_⟩
  cases s <;> simpa [op,hx] using hs

/-- In the 2+1 distribution of three rows across two blocks, the two
values on one block determine its linear and constant coefficients. -/
theorem two_values (h : x ≠ y) (ha : f.a = g.a)
    (hx : val f x = val g x) (hy : val f y = val g y) : f = g := by
  have ht := divided h hx hy
  have hb : f.b = g.b := by simpa [ha,sub_eq_zero] using ht
  have hc : f.c = g.c := by unfold val at hx; simpa [ha,hb] using hx
  cases f
  cases g
  simp_all

/-- A small rational ratio of leading terms compresses the set of
forbidden shifts to a single short integer interval. -/
theorem scaled_collision {A B l r w z : ZMod p}
    (hf : f.a = A*l) (hg : g.a = A*r)
    (he : f.a*w+f.b = B*(g.a*z+g.b)) :
    B*g.b-f.b = A*(l*w-B*r*z) := by
  rw [hf,hg] at he
  linear_combination -he

end Rolling
