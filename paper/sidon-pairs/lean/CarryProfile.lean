import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-! Bounded incidence for pairs of vectors over a finite alphabet.
There is no restriction on the number of coordinates. -/

namespace SingerCarry.Profile
open Finset

abbrev Code (A K : Type*) := Set ((K → A) × (Bool → A))

variable {A J K H E : Type*}

def profile (B : K → J → A) (X : Bool → J → A) : Code A K :=
  Set.range fun j => (fun k => B k j, fun i => X i j)

theorem transfer {B : K → J → A} {X Y : Bool → J → A}
    (h : profile B X = profile B Y) (j : J) :
    ∃ q, (∀ k, B k q = B k j) ∧ ∀ i, X i q = Y i j := by
  have hm : ((fun k => B k j), fun i => Y i j) ∈ profile B X := h.symm ▸ ⟨j,rfl⟩
  obtain ⟨q,hq⟩ := hm
  have he := Prod.mk.inj hq
  exact ⟨q, congrFun he.1, congrFun he.2⟩

variable (v : A → ℚ) [Fintype K]

def defect (B : K → J → A) (X : Bool → J → A) : Prop :=
  ∃ (a : Bool → ℚ) (b : K → ℚ), a ≠ 0 ∧ ∀ j,
    (∑ i, a i * v (X i j)) = ∑ k, b k * v (B k j)

def shared (X Y : Bool → J → A) : Prop :=
  ∃ a : Bool → ℚ, a ≠ 0 ∧ ∀ j,
    (∑ i, a i * v (X i j)) = ∑ i, a i * v (Y i j)

def inside (X Y : Bool → J → A) : Prop :=
  ∀ i, ∃ b : Bool → ℚ, ∀ j, v (Y i j) = ∑ k, b k * v (X k j)

theorem shared_of_defect {B : K → J → A} {X Y : Bool → J → A}
    (hd : defect v B X) (h : profile B X = profile B Y) : shared v X Y := by
  obtain ⟨a,b,ha,hab⟩ := hd
  refine ⟨a,ha,fun j => ?_⟩
  obtain ⟨q,hB,hX⟩ := transfer h j
  rw [hab j]
  simpa only [hB,hX] using (hab q).symm

theorem same_pair (hv : Function.Injective v) {B X Y : Bool → J → A}
    (hs : inside v B X) (h : profile B X = profile B Y) : X = Y := by
  funext i j
  obtain ⟨q,hB,hX⟩ := transfer h j
  obtain ⟨b,hb⟩ := hs i
  apply hv
  rw [← hX, hb j, hb q]
  simp only [hB]

variable [Fintype A] [Fintype H] [DecidableEq K] [DecidableEq H]

theorem bounded (hv : Function.Injective v)
    (B : K → J → A) (C : H → J → A)
    (X Y : E → Bool → J → A) (S : Finset E)
    (hX : ∀ e ∈ S, defect v B (X e)) (hY : ∀ e ∈ S, defect v C (Y e))
    (hpair : ∀ e ∈ S, ∀ f ∈ S, e ≠ f →
      shared v (X e) (X f) → shared v (Y e) (Y f) →
      inside v (X e) (X f) ∧ X e ≠ X f) :
    S.card ≤ Fintype.card (Code A K × Code A H) * Fintype.card (Code A Bool) := by
  classical
  let code := fun e => (profile B (X e), profile C (Y e))
  have small (z : Code A K × Code A H) (_ : z ∈ univ) :
      (S.filter fun e => code e = z).card ≤ Fintype.card (Code A Bool) := by
    let T := S.filter fun e => code e = z
    have hT (e f : E) (he : e ∈ T) (hf : f ∈ T) (hne : e ≠ f) :
        inside v (X e) (X f) ∧ X e ≠ X f := by
      obtain ⟨h1,h2⟩ := mem_filter.mp he
      obtain ⟨h3,h4⟩ := mem_filter.mp hf
      have eq := Prod.mk.inj (show (profile B (X e), profile C (Y e)) =
        (profile B (X f), profile C (Y f)) from h2.trans h4.symm)
      exact hpair e h1 f h3 hne (shared_of_defect v (hX e h1) eq.1)
        (shared_of_defect v (hY e h1) eq.2)
    rcases T.eq_empty_or_nonempty with h | ⟨e,he⟩
    · change T.card ≤ _
      simp [h]
    let p := fun f => profile (X e) (X f)
    have hi : Set.InjOn p ↑T := by
      intro f hf g hg hfg
      by_contra hne
      obtain ⟨-,hXfg⟩ := hT f g hf hg hne
      rcases eq_or_ne e f with rfl | h
      · have heq := same_pair v hv (hT e g hf hg hne).1 (Eq.symm hfg)
        exact hXfg heq.symm
      · exact hXfg (same_pair v hv (hT e f he hf h).1 hfg)
    rw [show S.filter (fun e => code e = z) = T from rfl, ← card_image_of_injOn hi]
    exact card_le_univ _
  rw [card_eq_sum_card_fiberwise (f := code) (fun i _ => mem_univ (code i))]
  simpa using sum_le_sum small

#print axioms shared_of_defect
#print axioms same_pair
#print axioms bounded

end SingerCarry.Profile
