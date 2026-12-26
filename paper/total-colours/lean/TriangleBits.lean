import Bias
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000


def Jump (x : ℤ) := x=0 ∨ x=2 ∨ x= -2

/-- Starting from a valid choice at each corner, at least one corner
can be switched to its middle state, possibly switching others too. -/
theorem triangle_bits (a b c x y z : ℤ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hx : Jump x) (hy : Jump y) (hz : Jump z) :
    ∃ i j k : Bool, (i=true ∨ j=true ∨ k=true) ∧
      a+(if i then x else 0)-(if j then y else 0) ≠ 0 ∧
      b+(if j then y else 0)-(if k then z else 0) ≠ 0 ∧
      c+(if k then z else 0)-(if i then x else 0) ≠ 0 := by
  by_contra! hn
  have h1 := hn true false false (by simp)
  have h2 := hn false true false (by simp)
  have h3 := hn false false true (by simp)
  have h4 := hn false true true (by simp)
  have h5 := hn true false true (by simp)
  have h6 := hn true true false (by simp)
  have h7 := hn true true true (by simp)
  simp at h1 h2 h3 h4 h5 h6 h7
  clear hn
  unfold Jump at *
  omega

#print axioms triangle_bits
end
end ClackyTLIR.Split
