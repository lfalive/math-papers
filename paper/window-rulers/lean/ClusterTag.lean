import JointWindows
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open Finset
open scoped Classical
noncomputable section
namespace ClusterLabel

variable {p : ℕ} [Fact p.Prime]

/-- The leading coefficient, linear coefficient and constant are independent
before excluding a zero leading term and forbidden slopes. -/
structure Quad (p : ℕ) where
  a : ZMod p
  b : ZMod p
  c : ZMod p

def val (f : Quad p) (x : ZMod p) := f.a*x^2 + f.b*x + f.c

variable {f g : Quad p} {x y z t : ZMod p}

lemma divided (xy : x ≠ y) (hx : val f x = val g x) (hy : val f y = val g y) :
    (f.a-g.a)*(x+y)+(f.b-g.b) = 0 := by
  refine (mul_eq_zero.mp (show (x-y)*((f.a-g.a)*(x+y)+(f.b-g.b)) = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr xy)
  unfold val at hx hy
  linear_combination hx - hy

theorem determines (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : val f x = val g x) (hy : val f y = val g y) (hz : val f z = val g z) :
    f = g := by
  have h₁ := divided xy hx hy
  have h₂ := divided xz hx hz
  have ha : f.a = g.a := by
    have he : (y-z)*(f.a-g.a) = 0 := by linear_combination h₁ - h₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr yz))
  have hb : f.b = g.b := by simpa [ha,sub_eq_zero] using h₁
  have hc : f.c = g.c := by
    unfold val at hx
    simpa [ha,hb] using hx
  cases f
  cases g
  simp_all

/-- Simultaneous hits on two distinct neighbours of the same centre.
The signs and the constants in the two tests are allowed to differ. -/
theorem pair_hits (S : Finset (Quad p)) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    {s u A B : ZMod p} (hs : s ≠ 0) (hu : u ≠ 0)
    (hy : ∀ f ∈ S, val f x + s * val f y = A)
    (hz : ∀ f ∈ S, val f x + u * val f z = B) :
    S.card ≤ p := by
  have hi : Set.InjOn (fun f : Quad p => val f x) S := by
    intro f hf g hg hx
    have h₁ := (hy f hf).trans (hy g hg).symm
    have h₂ := (hz f hf).trans (hz g hg).symm
    change val f x = val g x at hx
    rw [hx] at h₁ h₂
    exact determines xy xz yz hx (mul_left_cancel₀ hs (add_left_cancel h₁))
      (mul_left_cancel₀ hu (add_left_cancel h₂))
  have h := card_le_univ (S.image fun f => val f x)
  rwa [card_image_of_injOn hi, ZMod.card] at h

lemma shift_square (f : Quad p) (t x : ZMod p) (hl : f.b = 2*f.a*t) :
    val f x = f.a*(x+t)^2 + (f.c-f.a*t^2) := by
  unfold val
  rw [hl]
  ring

/-- Randomization preserves the signed decoder at nonexceptional slopes. -/
theorem recover (hp : 2 < p) {s u v w : Bool}
    {a b c d : ZMod p} (ha : f.a ≠ 0) (hl : f.b = 2*f.a*t)
    (hn : a+b+2*t ≠ 0) (hs : a+b = c+d)
    (hb : JointWindows.sign s + JointWindows.sign u = JointWindows.sign v + JointWindows.sign w)
    (he : (JointWindows.sign s : ZMod p)*val f a + JointWindows.sign u*val f b =
      JointWindows.sign v*val f c + JointWindows.sign w*val f d) :
    (a = c ∧ s = v ∧ b = d ∧ u = w) ∨ (a = d ∧ s = w ∧ b = c ∧ u = v) := by
  have hb' := congrArg (fun x : ℤ => (x : ZMod p)) hb
  simp only [Int.cast_add] at hb'
  simp only [shift_square f t _ hl] at he
  have h₀ : a+t+(b+t) = c+t+(d+t) := by linear_combination hs
  have hn' : a+t+(b+t) ≠ 0 := by rwa [show a+t+(b+t) = a+b+2*t by ring]
  have hw : (JointWindows.sign s : ZMod p)*(a+t)^2 + JointWindows.sign u*(b+t)^2 =
      JointWindows.sign v*(c+t)^2 + JointWindows.sign w*(d+t)^2 := by
    apply mul_left_cancel₀ ha
    linear_combination he - (f.c-f.a*t^2)*hb'
  simpa using JointWindows.signed hp h₀ hn' hb hw

end ClusterLabel
