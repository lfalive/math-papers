import TwoLayer
namespace OddProjectionResearch
open Finset
noncomputable section

/-- Finite displacement/gap multiplicities have a ratio at which the
weighted number of matching pairs is odd, as soon as there is an odd
positive displacement and an odd positive height gap. -/
theorem odd_gap_ratio (A B : Finset ℝ) (m n : ℝ→ℕ)
    (hA : ∃ a∈A, Odd (m a)) (hB : ∃ b∈B, Odd (n b))
    (ha : ∀ a∈A,0<a) (hb : ∀ b∈B,0<b) :
    ∃ r : ℝ,0<r ∧ Odd (∑ z ∈ A.product B,if z.1=r*z.2 then m z.1*n z.2 else 0) := by
  classical
  let Ao:=A.filter (fun a=>Odd (m a))
  let Bo:=B.filter (fun b=>Odd (n b))
  have hAo:Ao.Nonempty:=by obtain ⟨a,h,hm⟩:=hA;exact ⟨a,mem_filter.mpr ⟨h,hm⟩⟩
  have hBo:Bo.Nonempty:=by obtain ⟨b,h,hn⟩:=hB;exact ⟨b,mem_filter.mpr ⟨h,hn⟩⟩
  let a:=Ao.max' hAo
  let b:=Bo.min' hBo
  have ham:a∈A ∧ Odd (m a):=mem_filter.mp (max'_mem Ao hAo)
  have hbm:b∈B ∧ Odd (n b):=mem_filter.mp (min'_mem Bo hBo)
  have hap:=ha a ham.1
  have hbp:=hb b hbm.1
  let r:=a/b
  have hr:0<r:=div_pos hap hbp
  let w (z:ℝ×ℝ):ℕ:=if z.1=r*z.2 then m z.1*n z.2 else 0
  have hmatch:a=r*b:=by dsimp [r];field_simp
  have hwodd : Odd (w (a,b)) := by dsimp [w];rw [ite_eq_left hmatch];exact ham.2.mul hbm.2
  have hmem:(a,b)∈A.product B:=mem_product.mpr ⟨ham.1,hbm.1⟩
  have heven : ∀ z∈(A.product B).erase (a,b), Even (w z) := by
    intro z hz
    obtain ⟨x,y⟩:=z
    have hz' := mem_erase.mp hz
    have hxy := mem_product.mp hz'.2
    rcases Nat.even_or_odd (w (x,y)) with H|H
    · exact H
    · exfalso
      by_cases Hxy:x=r*y
      · have ho : Odd (m x*n y) := by simpa [w,Hxy] using H
        have hoxhoy:=Nat.odd_mul.mp ho
        have hxle:x≤a:=le_max' Ao x (mem_filter.mpr ⟨hxy.1,hoxhoy.1⟩)
        have hyle:b≤y:=min'_le Bo y (mem_filter.mpr ⟨hxy.2,hoxhoy.2⟩)
        have hEq:b=y := by
          by_contra Hne
          have hlt:b<y:=lt_of_le_of_ne hyle Hne
          have Hmul:=mul_lt_mul_of_pos_left hlt hr
          linarith
        have hxEq:x=a:=by rw [Hxy,←hEq,←hmatch]
        exact hz'.1 (Prod.ext hxEq hEq.symm)
      · simp [w,Hxy] at H
  have aux (S : Finset (ℝ×ℝ)) (hS : ∀ z∈S, Even (w z)) : Even (∑ z ∈ S,w z) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert z S hz ih =>
      rw [sum_insert hz]
      exact (hS z (mem_insert_self _ _)).add (ih (fun y hy=>hS y (mem_insert_of_mem hy)))
  have hsum := aux ((A.product B).erase (a,b)) heven
  refine ⟨r,hr,?_⟩
  change Odd (∑ z ∈ A.product B,w z)
  rw [←sum_erase_add _ _ hmem]
  exact hsum.add_odd hwodd

#print axioms odd_gap_ratio
end
end OddProjectionResearch
