import TwinOne
import TwinPrice
namespace JointGrid.Whole
open Finset JointGrid.Rulers JointGrid.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {ι : Type*}

structure TwoNat (V S : Finset ℕ) (u v u' v' : ℕ) : Prop where
  free : Unblocked V u v
  target : ∀ t ∈ S, u+v ≠ t
  across : u+v ≠ u'+v'
  slant : ∀ a ∈ V, u+v ≠ u'+a
  mid : u+v ≠ u'+u'

structure ThreeNat (V : Finset ℕ) (u v w w' : ℕ) : Prop where
  old : ∀ a ∈ V, u+v ≠ w+a
  dbl : u+v ≠ w+w
  cross : u+w ≠ v+w'

structure Guard (V S : Finset ℕ) (r f : ι → ℕ)  : Prop extends Alone V S r f where
  inj : Function.Injective r
  two : ∀ ⦃i j⦄, i ≠ j → ∀ s t,
    TwoNat V S (pt r f i s) (pt r f j t) (pt r f i (!s)) (pt r f j (!t))
  three : ∀ ⦃i j k⦄, i ≠ j → i ≠ k → j ≠ k → ∀ s t b,
    ThreeNat V (pt r f i s) (pt r f j t) (pt r f k b) (pt r f k (!b))
  four : ∀ ⦃i j k l⦄, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ∀ s t b d, pt r f i s + pt r f j t ≠ pt r f k b + pt r f l d

theorem to_guard [Fintype ι] {V S : Finset ℕ} {r f : ι → ℕ} {x : ι → ℝ}
    (hi : Function.Injective r) (ha : Alone V S r f)
    (hx : ∀ i, x i = f i) (h : ClearBlock V S r x) : Guard V S r f := by
  have ht (i : ι) (b) : val r x i b = (pt r f i b : ℝ) := val_nat (ha.low i) (hx i) b
  have hs (i : ι) (b) : (pt r f i b : ℝ) + pt r f i (!b) = r i := by
    exact_mod_cast pt_sum (ha.low i) b
  refine ⟨ha,hi,?_,?_,?_⟩
  · intro i j hij s t
    have hh := h.two hij s t
    rw [ht,ht] at hh
    have h1 := hs i s
    have h2 := hs j t
    refine ⟨hh.clear _ _ rfl rfl,?_,?_,?_,?_⟩
    · intro m hm
      exact_mod_cast hh.target m hm
    · intro he
      have h' := congrArg (fun n : ℕ => (n:ℝ)) he
      simp only [Nat.cast_add] at h'
      exact hh.opposite (by linarith)
    · intro a haw he
      have h' := congrArg (fun n : ℕ => (n:ℝ)) he
      simp only [Nat.cast_add] at h'
      exact hh.left a haw (by linarith)
    · intro he
      have h' := congrArg (fun n : ℕ => (n:ℝ)) he
      simp only [Nat.cast_add] at h'
      exact hh.left3 (by linarith)
  · intro i j k hij hik hjk s t b
    have hh := h.three hij hik hjk s t b
    rw [ht,ht,ht] at hh
    refine ⟨fun a haw => ?_,?_,?_⟩
    · exact_mod_cast hh.1 a haw
    · exact_mod_cast hh.2.1
    · intro he
      have h' := congrArg (fun n : ℕ => (n:ℝ)) he
      simp only [Nat.cast_add] at h'
      exact hh.2.2 (by linarith [hs k b])
  intro i j k l hij hik hil hjk hjl hkl s t b d
  have hh := h.four hij hik hil hjk hjl hkl s t b d
  simp only [ht] at hh
  exact_mod_cast hh

#print axioms to_guard
end
end JointGrid.Whole
