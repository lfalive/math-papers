import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Group.Action.Defs

/-! Greedy selection on a finite family of equations with assigned owners. -/

namespace SingerCarry.Greedy
open Finset

variable {I E : Type*} [DecidableEq I]

theorem incidences (R : Finset I) (U : Finset E) (s : E → Finset I)
    (hs : ∀ e ∈ U, s e ⊆ R) :
    (∑ i ∈ R, (U.filter fun e => i ∈ s e).card) = ∑ e ∈ U, (s e).card := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [← card_filter]
  congr 1
  ext i
  exact mem_filter.trans ⟨fun hi => hi.2, fun hi => ⟨hs e he hi, hi⟩⟩

theorem low (R : Finset I) (U : Finset E) (s : E → Finset I) (owner : E → I)
    (d D : ℕ) (hR : R.Nonempty)
    (hs : ∀ e ∈ U, s e ⊆ R) (ho : ∀ e ∈ U, owner e ∈ s e)
    (hd : ∀ i ∈ R, (U.filter fun e => owner e = i).card ≤ d)
    (hD : ∀ e ∈ U, (s e).card ≤ D) :
    ∃ i ∈ R, (U.filter fun e => i ∈ s e).card ≤ D*d := by
  have h1 : U.card ≤ R.card * d := by
    have hc := incidences R U (fun e => {owner e}) (fun e he =>
      singleton_subset_iff.mpr (hs e he (ho e he)))
    simp only [mem_singleton, eq_comm (b := owner _), card_singleton, sum_const, smul_eq_mul,
      mul_one] at hc
    rw [← hc]
    simpa using sum_le_sum hd
  by_contra! h
  have hl := sum_lt_sum_of_nonempty hR h
  rw [sum_const, smul_eq_mul, incidences R U s hs] at hl
  have hr : ∑ e ∈ U, (s e).card ≤ U.card * D := by simpa using sum_le_sum hD
  have h2 := Nat.mul_le_mul_right D h1
  rw [mul_assoc, mul_comm d D] at h2
  exact hl.not_ge (hr.trans h2)

variable (s : E → Finset I) (f : E → I → ℤ → ℤ) (t : E → ℤ)
    (owner : E → I) (d D : ℕ) (A : I → Finset ℤ)

theorem choose (R : Finset I) (U : Finset E)
    (hs : ∀ e ∈ U, s e ⊆ R) (ho : ∀ e ∈ U, owner e ∈ s e)
    (hd : ∀ i ∈ R, (U.filter fun e => owner e = i).card ≤ d)
    (hD : ∀ e ∈ U, (s e).card ≤ D)
    (hf : ∀ e ∈ U, ∀ i ∈ s e, Function.Injective (f e i))
    (hA : ∀ i ∈ R, D*d < (A i).card) :
    ∃ x : I → ℤ, (∀ i ∈ R, x i ∈ A i) ∧ ∀ e ∈ U, ∑ i ∈ s e, f e i (x i) ≠ t e := by
  classical
  induction R using Finset.strongInductionOn generalizing U with
  | _ R ih =>
    by_cases hR : R.Nonempty
    · obtain ⟨i,hi,hdeg⟩ := low R U s owner d D hR hs ho hd hD
      let M := U.filter fun e => i ∈ s e
      let U' := U.filter fun e => i ∉ s e
      have hsub : U' ⊆ U := filter_subset _ _
      have hs' : ∀ e ∈ U', s e ⊆ R.erase i := by
        intro e he j hj
        obtain ⟨hu,hn⟩ := mem_filter.mp he
        exact mem_erase.mpr ⟨fun h => hn (h ▸ hj), hs e hu hj⟩
      have hd' : ∀ j ∈ R.erase i, (U'.filter fun e => owner e = j).card ≤ d := by
        intro j hj
        exact (card_le_card (filter_subset_filter _ hsub)).trans (hd j (mem_erase.mp hj).2)
      obtain ⟨x,hx,hgood⟩ := ih (R.erase i) (erase_ssubset hi) U' hs'
        (fun e he => ho e (hsub he)) hd' (fun e he => hD e (hsub he))
        (fun e he => hf e (hsub he)) (fun j hj => hA j (mem_erase.mp hj).2)
      let B := fun e => (A i).filter fun z =>
        f e i z + ∑ j ∈ (s e).erase i, f e j (x j) = t e
      have hb (e : E) (he : e ∈ M) : (B e).card ≤ 1 := by
        obtain ⟨hu,hi'⟩ := mem_filter.mp he
        refine card_le_one.mpr fun a ha b hb => hf e hu i hi' ?_
        exact add_right_cancel ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      have hB : (M.biUnion B).card ≤ D*d := by
        refine card_biUnion_le.trans ((sum_le_sum hb).trans ?_)
        simpa [M] using hdeg
      obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card (hB.trans_lt (hA i hi))
      refine ⟨Function.update x i z, ?_, ?_⟩
      · intro j hj
        by_cases h : j = i
        · subst j
          simpa using hz
        rw [Function.update_of_ne h]
        exact hx j (mem_erase.mpr ⟨h,hj⟩)
      · intro e he
        by_cases h : i ∈ s e
        · have heq : (∑ j ∈ (s e).erase i, f e j (Function.update x i z j)) =
              ∑ j ∈ (s e).erase i, f e j (x j) := by
            refine sum_congr rfl fun j hj => ?_
            rw [Function.update_of_ne (mem_erase.mp hj).1]
          rw [← add_sum_erase _ _ h, Function.update_self, heq]
          intro bad
          exact hz' (mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he,h⟩, mem_filter.mpr ⟨hz,bad⟩⟩)
        · intro bad
          apply hgood e (mem_filter.mpr ⟨he,h⟩)
          refine Eq.trans ?_ bad
          refine sum_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (show j ≠ i from fun hji => h (hji ▸ hj))]
    · exact ⟨fun _ => 0, fun i hi => (hR ⟨i,hi⟩).elim,
        fun e he => (hR ⟨owner e, hs e he (ho e he)⟩).elim⟩

#print axioms incidences
#print axioms low
#print axioms choose

end SingerCarry.Greedy
