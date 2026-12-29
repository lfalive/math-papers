import XorThree
import Mathlib.Data.Fintype.Basic

/-! Three moves from an odd invariant subset, with a sharp example. -/
namespace XorOrbit
open Finset

variable {A : Finset ℕ} {b x y z t r s : ℕ}

/-- A single predicate, invariant by both displacements, can certify a short route. -/
def Separates (A : Finset ℕ) (r s : ℕ) : Prop :=
  ∃ U : Finset ℕ, U ⊆ A ∧ Odd U.card ∧
    (∀ u ∈ U, u ^^^ r ∈ A → u ^^^ r ∈ U) ∧
    (∀ u ∈ U, u ^^^ s ∈ A → u ^^^ s ∈ U)

theorem separator_three (hb : Fits A b)
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (ht : t ∈ A)
    (ne : x ≠ y) (ne' : z ≠ t) (h : Separates A (x ^^^ y) (z ^^^ t)) :
    Three A b (x,y) (z,t) := by
  obtain ⟨U,sub,ho,hr,hs⟩ := h
  have nr : ¬ Period A (x ^^^ y) := fun hp =>
    Nat.not_even_iff_odd.mpr ho (period_even (fun u hu => hr _ hu (hp u (sub hu))) (neqmask ne))
  by_contra hn
  have hn' : ¬Three A b (z,t) (x,y) := fun hh => hn (three_flip hh hx hy)
  have pr := stuck hb hx hy hz ht hn
  have ps := stuck hb hz ht hx hy hn'
  have hp := holes_shift pr ps (covered pr ps hx (by simpa only [start]) nr)
  have left : Period (U.filter (fun u => u ^^^ (x ^^^ y) ∈ A)) (x ^^^ y) := by
    intro u hu
    obtain ⟨hu,ha⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hr _ hu ha,by rw [cancel];exact sub hu⟩
  have right : Period (U.filter (fun u => u ^^^ (x ^^^ y) ∉ A)) (z ^^^ t) := by
    intro u hu
    obtain ⟨hu,hn⟩ := mem_filter.mp hu
    obtain ⟨hv,hm⟩ := mem_filter.mp (hp _ (mem_filter.mpr ⟨sub hu,hn⟩))
    exact mem_filter.mpr ⟨hs _ hu hv,hm⟩
  apply Nat.not_even_iff_odd.mpr ho
  have e := (period_even left (neqmask ne)).add (period_even right (neqmask ne'))
  rwa [card_filter_add_card_filter_not] at e

def five : Finset ℕ := {0,1,2,3,4}
theorem sharp_three :
    PairwiseOn five (Three five 3) ∧ ¬ Two five 3 (0,1) (1,2) := by
  constructor
  · have hb : Fits five 3 := by unfold Fits; decide +kernel
    intro x hx y hy z hz t ht hxy hzt
    exact separator_three hb hx hy hz ht hxy hzt
      ⟨five,Subset.refl _,by rw [Nat.odd_iff];decide,fun _ _ ha => ha,fun _ _ ha => ha⟩
  · have check : ∀ d e : Fin 8,
        (move five e (move five d 0),move five e (move five d 1)) ≠ (1,2) := by decide +kernel
    rintro ⟨_,⟨d,hd,rfl⟩,e,he,hh⟩
    exact check ⟨d,hd⟩ ⟨e,he⟩ hh.symm

#print axioms separator_three
#print axioms sharp_three

end XorOrbit
