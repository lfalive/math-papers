import XorFour
import Mathlib.Data.Fintype.Basic

/-! An eight-point example of diameter four. -/
namespace XorPaths
open XorMoves

def eight : Finset ℕ := {0,1,2,3,4,5,8,10}
def move (p : ℕ × ℕ) (d : ℕ) := (f eight d p.1, f eight d p.2)

lemma small : ∀ x∈eight, x<2^4 := by decide +kernel
lemma aperiodic : ∀ d : Fin 16, d.val ≠ 0 → ∃ w∈eight, w^^^d.val∉eight := by decide +kernel

theorem example_upper : FourConnected eight 4 :=
  diameter small fun d hd => aperiodic ⟨d,hd⟩

set_option maxHeartbeats 0 in
theorem check_three : ∀ d e g : Fin 16,
    move (move (move (0,1) d.val) e.val) g.val ≠ (1,3) := by decide +kernel

theorem no_three : ¬∃ p q, step eight 4 (0,1) p ∧ step eight 4 p q ∧ step eight 4 q (1,3) := by
  rintro ⟨p,q,⟨d,hd,hp⟩,⟨e,he,hq⟩,g,hg,hout⟩
  subst p
  subst q
  exact check_three ⟨d,hd⟩ ⟨e,he⟩ ⟨g,hg⟩ hout.symm

theorem sharp :
    (0:ℕ) ∈ eight ∧ 1 ∈ eight ∧ 3 ∈ eight ∧
    four eight 4 (0,1) (1,3) ∧
    ¬∃ p q, step eight 4 (0,1) p ∧ step eight 4 p q ∧ step eight 4 q (1,3) := by
  have h0 : 0 ∈ eight := by decide
  have h1 : 1 ∈ eight := by decide
  have h3 : 3 ∈ eight := by decide
  exact ⟨h0,h1,h3,example_upper 0 h0 1 h1 1 h1 3 h3 (by decide) (by decide), no_three⟩

#print axioms aperiodic
#print axioms example_upper
#print axioms check_three
#print axioms sharp
end XorPaths
