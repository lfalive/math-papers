import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation
import Mathlib.Data.Nat.Bitwise
/-! Partial translations, their diagonal action and a lemma on two bipartitions. -/
namespace XorMoves

def f (A : Finset ℕ) (d x : ℕ) := if x ^^^ d ∈ A then x ^^^ d else x

def step (A : Finset ℕ) (b : ℕ) (u v : ℕ × ℕ) :=
  ∃ d : ℕ, d < 2^b ∧ v = (f A d u.1, f A d u.2)

abbrev R (A : Finset ℕ) (b : ℕ) := Relation.ReflTransGen (step A b)

theorem xor_cancel (x y : ℕ) : x ^^^ (x ^^^ y) = y := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem xor_cancel_right (x y : ℕ) : (x ^^^ y) ^^^ y = x := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem xor_swap (x y z : ℕ) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by
  rw [← Nat.xor_assoc, Nat.xor_comm x y, Nat.xor_assoc]

theorem cross_status (A : Finset ℕ) (P Q : ℕ→Prop) (a c z w : ℕ) (ha : a∈A) (hc : c∈A) (hz : z∈A) (hw : w∈A)
    (pa : P a) (pc : ¬P c) (qz : Q z) (qw : ¬Q w) :
    ∃ u∈A, ∃ v∈A, P u ∧ ¬P v ∧ ((Q u ∧ ¬Q v) ∨ (¬Q u ∧ Q v)) := by
  classical
  by_cases qa : Q a <;> by_cases qc : Q c
  · by_cases pw : P w
    · exact ⟨w,hw,c,hc,pw,pc,Or.inr ⟨qw,qc⟩⟩
    · exact ⟨a,ha,w,hw,pa,pw,Or.inl ⟨qa,qw⟩⟩
  · exact ⟨a,ha,c,hc,pa,pc,Or.inl ⟨qa,qc⟩⟩
  · exact ⟨a,ha,c,hc,pa,pc,Or.inr ⟨qa,qc⟩⟩
  · by_cases pz : P z
    · exact ⟨z,hz,c,hc,pz,pc,Or.inl ⟨qz,qc⟩⟩
    · exact ⟨a,ha,z,hz,pa,pz,Or.inr ⟨qa,qz⟩⟩

#print axioms cross_status
end XorMoves
