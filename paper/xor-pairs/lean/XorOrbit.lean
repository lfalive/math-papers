import XorFour

/-! The diagonal action of partial xor translations on ordered pairs. -/
namespace XorOrbit
open Finset
abbrev Pair := ℕ × ℕ

abbrev move := XorMoves.f
abbrev edge := XorMoves.step
abbrev Two := XorPaths.two
def Period (A : Finset ℕ) (r : ℕ) := ∀ x ∈ A, x ^^^ r ∈ A
def Free (A : Finset ℕ) := ∀ r : ℕ, r ≠ 0 → ¬Period A r
def PairwiseOn (A : Finset ℕ) (R : Pair → Pair → Prop) :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ t ∈ A,
    x ≠ y → z ≠ t → R (x,y) (z,t)
def Double (A : Finset ℕ) (b : ℕ) :=
  2 ≤ A.card ∧ PairwiseOn A (Relation.ReflTransGen (edge A b))
variable {A : Finset ℕ} {b d x y z t u v r : ℕ}

abbrev cancel := XorMoves.xor_cancel_right
abbrev start := XorMoves.xor_cancel

theorem neqmask (h : x ≠ y) : x ^^^ y ≠ 0 := by
  intro he
  have := start x y
  rw [he, Nat.xor_zero] at this
  exact h this

theorem stay (d : ℕ) (hx : x ∈ A) : move A d x ∈ A := by
  unfold move XorMoves.f
  split <;> assumption

theorem twice (d : ℕ) (hx : x ∈ A) : move A d (move A d x) = x := by
  unfold move XorMoves.f
  by_cases h : x ^^^ d ∈ A <;> simp [h, hx]

theorem back {p q : Pair} (h : edge A b p q) (h₁ : p.1 ∈ A) (h₂ : p.2 ∈ A) :
    edge A b q p := by
  obtain ⟨d,hd,rfl⟩ := h
  exact ⟨d,hd,by simp [twice d h₁,twice d h₂]⟩

theorem backTwo {p q : Pair} (h : Two A b p q) (h₁ : p.1 ∈ A) (h₂ : p.2 ∈ A) :
    Two A b q p := by
  obtain ⟨s,hu,hv⟩ := h
  refine ⟨s,?_,back hu h₁ h₂⟩
  obtain ⟨d,_,rfl⟩ := hu
  exact back hv (stay d h₁) (stay d h₂)

def Fits (A : Finset ℕ) (b : ℕ) := ∀ x ∈ A, x < 2^b

theorem separate (bound : Fits A b) (hx : x ∈ A) (hy : y ∈ A)
    (hu : u ∈ A) (hv : v ∈ A) (h : ¬ (u ^^^ (x ^^^ y) ∈ A ↔ v ^^^ (x ^^^ y) ∈ A)) :
    Two A b (x,y) (u,v) := by
  by_cases hs : u ^^^ (x ^^^ y) ∈ A
  · exact XorPaths.out_two (y := y) bound hx hu hv hs (fun ht => h (iff_of_true hs ht))
  have ht : v ^^^ (x ^^^ y) ∈ A := by
    by_contra ht
    exact h (iff_of_false hs ht)
  rw [Nat.xor_comm x y] at hs ht
  exact XorPaths.two_flip (XorPaths.out_two (y := x) bound hy hv hu ht hs)

theorem missing (h : ¬Period A r) : ∃ w ∈ A, w ^^^ r ∉ A := by
  classical
  by_contra! hn
  exact h hn

theorem same_mask (hb : Fits A b)
    (hx : x ∈ A) (hz : z ∈ A) (ht : t ∈ A)
    (h : x ^^^ y = z ^^^ t) : edge A b (x,y) (z,t) :=
  XorPaths.align hz ht (hb _ hx) (hb _ hz) h

theorem idle (A : Finset ℕ) (b : ℕ) (p : Pair) : edge A b p p :=
  ⟨0, Nat.two_pow_pos _, by simp [XorMoves.f]⟩

#print axioms twice
#print axioms back
#print axioms backTwo
#print axioms separate
#print axioms same_mask

end XorOrbit
