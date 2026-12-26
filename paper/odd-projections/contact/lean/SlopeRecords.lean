import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Removing the first two lists of paired slope records, Section 17. -/
namespace FourContact
open Finset
open scoped Classical
noncomputable section

abbrev Bit := ZMod 2

variable {I D : Type}

def occ (x y : D) : Bit := if x = y then 1 else 0

lemma vanish (x : Bit) : x + x = 0 := by
  rw [← two_mul, show (2 : Bit) = 0 by decide, zero_mul]

theorem diagonal (s : Finset I) (g : I → I → Bit)
    (h : ∀ x y, g x y = g y x) :
    ∑ x ∈ s, ∑ y ∈ s, g x y = ∑ x ∈ s, g x x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [sum_insert hx, sum_add_distrib, ih]
    rw [show ∑ y ∈ s, g y x = ∑ y ∈ s, g x y from
      sum_congr rfl (fun y _ => h y x)]
    generalize ∑ y ∈ s, g x y = a
    rw [add_assoc, ← add_assoc a, vanish, zero_add]

structure Opposites (I : Type) where
  V : Finset I
  O : I → Finset I
  inside : ∀ i, O i ⊆ V
  symm : ∀ i j, i ∈ O j ↔ j ∈ O i

namespace Opposites
variable (G : Opposites I)

lemma reverse (g : I → I → Bit) :
    ∑ v ∈ G.V, ∑ w ∈ G.O v, g w v = ∑ v ∈ G.V, ∑ w ∈ G.O v, g v w := by
  have t (v : I) : G.O v = G.V.filter (fun w => w ∈ G.O v) := by
    ext w
    simp only [mem_filter]
    exact ⟨fun h => ⟨G.inside v h,h⟩,And.right⟩
  have e (f : I → I → Bit) : ∑ v ∈ G.V, ∑ w ∈ G.O v, f v w =
      ∑ v ∈ G.V, ∑ w ∈ G.V, if w ∈ G.O v then f v w else 0 := by
    refine sum_congr rfl fun v _ => ?_
    nth_rw 1 [t v]
    rw [sum_filter]
  rw [e (fun v w => g w v), e g, sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by simp only [G.symm v w]

def residual (R : I → I → I → D) (d : D) : Bit :=
  ∑ v ∈ G.V, ∑ w ∈ G.O v, ∑ z ∈ G.V \ G.O v, occ (R v w z) d

def allPairs (R : I → I → I → D) (d : D) : Bit :=
  ∑ v ∈ G.V, ∑ w ∈ G.O v, ∑ z ∈ G.V, occ (R v w z) d

def first (R : I → I → I → D) (d : D) : Bit :=
  ∑ v ∈ G.V, ∑ w ∈ G.O v, occ (R w v v) d

theorem cancel (R : I → I → I → D) (h : ∀ i j k, R i j k = R i k j) (d : D) :
    G.first R d + G.allPairs R d = G.residual R d := by
  have he : G.allPairs R d = G.first R d + G.residual R d := by
    unfold allPairs first residual
    rw [G.reverse (fun v w => occ (R v w w) d), ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← diagonal (G.O v) (fun w z => occ (R v w z) d) (fun w z => by rw [h])]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [add_comm, sum_sdiff (G.inside v)]
  rw [he, ← add_assoc, vanish, zero_add]


/-- The records that can survive the first cancellation. -/
def Active (v w z : I) := v ∈ G.V ∧ w ∈ G.O v ∧ z ∈ G.V \ G.O v

lemma residual_zero (R : I → I → I → D) (d : D)
    (h : ∀ v w z, G.Active v w z → R v w z ≠ d) : G.residual R d = 0 := by
  exact sum_eq_zero fun v hv => sum_eq_zero fun w hw => sum_eq_zero fun z hz =>
    ite_eq_right (h v w z ⟨hv,hw,hz⟩)

lemma residual_one (R : I → I → I → D) (p q t : I)
    (ha : G.Active p q t)
    (h : ∀ v w z, G.Active v w z → R v w z = R p q t → v = p ∧ w = q ∧ z = t) :
    G.residual R (R p q t) = 1 := by
  unfold residual
  rw [sum_eq_single_of_mem p ha.1]
  · rw [sum_eq_single_of_mem q ha.2.1]
    · rw [sum_eq_single_of_mem t ha.2.2]
      · exact ite_eq_left rfl
      · exact fun z hz hzt => ite_eq_right fun eq => hzt (h p q z ⟨ha.1,ha.2.1,hz⟩ eq).2.2
    · exact fun w hw hwq => sum_eq_zero fun z hz =>
        ite_eq_right fun eq => hwq (h p w z ⟨ha.1,hw,hz⟩ eq).2.1
  · exact fun v hv hvp => sum_eq_zero fun w hw => sum_eq_zero fun z hz =>
      ite_eq_right fun eq => hvp (h v w z ⟨hv,hw,hz⟩ eq).1

def topList (Z : I → D) (d : D) : Bit := ∑ v ∈ G.V, occ (Z v) d

lemma top_one (Z : I → D) (p : I) (hp : p ∈ G.V)
    (h : ∀ v ∈ G.V, Z v = Z p → v = p) : G.topList Z (Z p) = 1 := by
  unfold topList
  rw [sum_eq_single_of_mem p hp]
  · exact ite_eq_left rfl
  · exact fun v hv hvp => ite_eq_right fun eq => hvp (h v hv eq)

/-- Every unsuppressed vector occurs evenly, with the last three rows
    collected in the parity function E. -/
def EvenLists (R : I → I → I → D) (Z : I → D) (E : D → Bit) :=
  ∀ d, G.first R d + G.allPairs R d + G.topList Z d + E d = 0

lemma needsResidual (R : I → I → I → D) (Z : I → D) (E : D → Bit)
    (hs : ∀ i j k, R i j k = R i k j) (he : G.EvenLists R Z E)
    (p : I) (hp : p ∈ G.V) (hz : ∀ v ∈ G.V, Z v = Z p → v = p)
    (hz' : E (Z p) = 0) :
    ∃ v w z, G.Active v w z ∧ R v w z = Z p := by
  by_contra! no
  have h := he (Z p)
  rw [G.cancel R hs, G.top_one Z p hp hz, hz',
    G.residual_zero R _ no, zero_add, add_zero] at h
  exact one_ne_zero h

lemma needsTop (R : I → I → I → D) (Z : I → D) (E : D → Bit)
    (hs : ∀ i j k, R i j k = R i k j) (he : G.EvenLists R Z E)
    (p q t : I) (ha : G.Active p q t)
    (hu : ∀ v w z, G.Active v w z → R v w z = R p q t → v = p ∧ w = q ∧ z = t)
    (hz : E (R p q t) = 0) :
    ∃ v ∈ G.V, Z v = R p q t := by
  by_contra! no
  have h := he (R p q t)
  have ht : G.topList Z (R p q t) = 0 := sum_eq_zero fun v hv => ite_eq_right (no v hv)
  rw [G.cancel R hs, G.residual_one R p q t ha hu, ht, hz, add_zero, add_zero] at h
  exact one_ne_zero h

end Opposites
end
end FourContact

#print axioms FourContact.diagonal
#print axioms FourContact.Opposites.cancel
#print axioms FourContact.Opposites.needsTop
#print axioms FourContact.Opposites.needsResidual
