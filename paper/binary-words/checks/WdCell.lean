import WdSplit
import Mathlib.Data.Finset.Prod

/-! Joint high blocks. Freeze the borrow once for an entire family
of pairs of words and charge only a factor two in interval length. -/
open Finset
namespace BinaryDictionary

theorem frame {n U m : ℕ} (hu : 0<U) (hn : U*(64*m) ≤ n) (hm : 0<m) :
    ∃ a b r : ℕ, a<b ∧ b≤U ∧ U≤2*(b-a) ∧ 25*m≤r ∧
      ∀ u ∈ Ico a b, ∃ v<U, n=U*r+u+v := by
  have hq := (Nat.le_div_iff_mul_le hu).mpr (show 64*m*U ≤ n by rwa [mul_comm])
  have hr := Nat.mod_lt n hu
  have he := Nat.mod_add_div n U
  by_cases h : U ≤ 2*(n%U+1)
  · refine ⟨0,n%U+1,n/U,by omega,by omega,by omega,by omega,?_⟩
    intro u hx
    obtain ⟨_,ht⟩ := mem_Ico.mp hx
    exact ⟨n%U-u,by omega,by omega⟩
  · refine ⟨n%U+1,U,n/U-1,by omega,by omega,by omega,by omega,?_⟩
    intro u hx
    obtain ⟨h1,h2⟩ := mem_Ico.mp hx
    have ee : U*(n/U-1)+U=U*(n/U) := by
      rw [←Nat.mul_succ,show (n/U-1).succ=n/U by omega]
    exact ⟨U+n%U-u,by omega,by omega⟩

theorem high_positions {M x y r : ℕ} (hx : x<M) (hy : y<M)
    (hr : 25*(M*M) ≤ r) :
    ∃ j ∈ Ico (24*(M*M)) (25*(M*M)), j%M=x ∧ ((r-j)/M)%M=y := by
  obtain ⟨b,hb,he⟩ := offset hx r
  let d := b+M*y
  have hd : d < M*M :=
    (Nat.add_lt_add_right hb (M*y)).trans_le
      (by rw [add_comm,←Nat.mul_succ]; exact Nat.mul_le_mul_left M hy)
  obtain ⟨c,hc,hcd⟩ := offset hd r
  have hmod : M ∣ M*M := dvd_mul_right _ _
  have hc' : c ≡ x [MOD M] := by
    have e : d ≡ b [MOD M] := Nat.add_mul_mod_self_left b M y
    have g := (hcd.of_dvd hmod).trans he.symm
    rw [add_comm d] at g
    exact e.add_right_cancel g
  let j := c+(M*M)*24
  have h : j=c+24*(M*M) := by unfold j; rw [mul_comm (M*M)]
  have hj : j ≡ c [MOD M*M] := Nat.add_mul_mod_self_left _ _ _
  have hv : r-j ≡ d [MOD M*M] := by
    apply hj.add_left_cancel
    rw [Nat.add_sub_of_le (by omega : j≤r),add_comm c]
    exact hcd.symm
  refine ⟨j,mem_Ico.mpr ⟨by omega,by omega⟩,
    (show j%M=x%M from (hj.of_dvd hmod).trans hc').trans (Nat.mod_eq_of_lt hx),?_⟩
  rw [←Nat.mod_mul_right_div_self,hv,Nat.mod_eq_of_lt hd]
  unfold d
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hb,zero_add]

theorem interval_indices {M r : ℕ} (hr : 25*(M*M) ≤ r)
    (C : Finset ℕ) (hc : ∀ x ∈ C, x<M) :
    ∃ J ⊆ Ico (24*(M*M)) (25*(M*M)), J.card=C.card*C.card ∧
      ∀ j ∈ J, j%M∈C ∧ (r-j)/M%M∈C := by
  let f := fun j : ℕ => (j%M,(r-j)/M%M)
  let B := C ×ˢ C
  have H : ∀ w ∈ B, ∃ j ∈ Ico (24*(M*M)) (25*(M*M)), f j=w := by
    rintro ⟨x,y⟩ hw
    obtain ⟨h1,h2⟩ := mem_product.mp hw
    obtain ⟨j,hj,he,hf⟩ := high_positions (hc x h1) (hc y h2) hr
    exact ⟨j,hj,Prod.ext he hf⟩
  let g := fun w : ℕ × ℕ => if hw : w ∈ B then (H w hw).choose else 0
  have hg (w) (hw : w ∈ B) : g w ∈ Ico (24*(M*M)) (25*(M*M)) ∧ f (g w)=w := by
    rw [show g w = _ from dite_eq_left hw]
    exact (H w hw).choose_spec
  refine ⟨B.image g,?_,?_,?_⟩
  · intro j hj
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    exact (hg w hw).1
  · rw [card_image_of_injOn,show B.card = _ from card_product C C]
    intro w hw z hz he
    exact (hg w hw).2.symm.trans ((congrArg f he).trans (hg z hz).2)
  · intro j hj
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    exact mem_product.mp (show f (g w) ∈ B by rwa [(hg w hw).2])

end BinaryDictionary

#print axioms BinaryDictionary.frame
#print axioms BinaryDictionary.high_positions
#print axioms BinaryDictionary.interval_indices
