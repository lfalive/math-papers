import GapRatioParity
namespace OddProjectionResearch
open Finset
noncomputable section

/-- If each nonempty fiber has at most two points, an oriented pair per
collision exactly measures the loss in image cardinality. -/
theorem double_fiber_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α→β) (key : α→ℝ)
    (hcap : ∀ y∈S.image f,(S.filter (fun x=>f x=y)).card≤2)
    (hinj : ∀ x∈S,∀ y∈S,f x=f y → key x=key y → x=y) :
    S.card=(S.image f).card+((S.product S).filter (fun xy=>f xy.1=f xy.2 ∧ key xy.1<key xy.2)).card := by
  classical
  let T:=S.image f
  let C:=(S.product S).filter (fun xy=>f xy.1=f xy.2 ∧ key xy.1<key xy.2)
  let F (y:β):=S.filter (fun x=>f x=y)
  let G (y:β):=C.filter (fun xy=>f xy.1=y)
  have hS : S.card=∑ y∈T,(F y).card := card_eq_sum_card_fiberwise (fun x hx=>mem_image.mpr ⟨x,hx,rfl⟩)
  have hC : C.card=∑ y∈T,(G y).card := card_eq_sum_card_fiberwise (fun xy hxy=>mem_image.mpr ⟨xy.1,(mem_product.mp (mem_filter.mp hxy).1).1,rfl⟩)
  have hG (y:β) : G y=((F y).product (F y)).filter (fun xy=>key xy.1<key xy.2) := by
    ext ⟨x,z⟩
    constructor
    · intro h
      have H:=mem_filter.mp h
      have Hc:=mem_filter.mp H.1
      have Hs:=mem_product.mp Hc.1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨Hs.1,H.2⟩,mem_filter.mpr ⟨Hs.2,Hc.2.1.symm.trans H.2⟩⟩,Hc.2.2⟩
    · intro h
      have H:=mem_filter.mp h
      have Hs:=mem_product.mp H.1
      have Hx:=mem_filter.mp Hs.1
      have Hz:=mem_filter.mp Hs.2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨Hx.1,Hz.1⟩,Hx.2.trans Hz.2.symm,H.2⟩,Hx.2⟩
  have hcount (y:β) (hy:y∈T) : (F y).card=1+(G y).card := by
    have hp:0<(F y).card:=by
      obtain ⟨x,hx,hf⟩:=mem_image.mp hy
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hf⟩⟩
    have hc := hcap y hy
    have H:(F y).card=1 ∨ (F y).card=2:=by change (F y).card≤2 at hc;omega
    rcases H with H|H
    · obtain ⟨x,hx⟩:=card_eq_one.mp H
      rw [hG,hx]
      simp
    · obtain ⟨x,z,hne,hxz⟩:=card_eq_two.mp H
      have hx : x∈F y:=by rw [hxz];simp
      have hz : z∈F y:=by rw [hxz];simp
      have hkey : key x≠key z := by
        intro Hk
        exact hne (hinj x (mem_filter.mp hx).1 z (mem_filter.mp hz).1 ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm) Hk)
      rcases lt_or_gt_of_ne hkey with hlt|hlt
      · have hG' : G y={(x,z)} := by
          rw [hG,hxz];ext ⟨a,b⟩
          constructor
          · intro hab
            have H:=mem_filter.mp hab
            have Hs:=mem_product.mp H.1
            simp only [mem_insert,mem_singleton] at Hs
            rcases Hs with ⟨ha|ha,hb|hb⟩ <;> subst a <;> subst b <;> simp_all; linarith
          · intro hab
            have he:=mem_singleton.mp hab
            injection he with ha hb
            subst a;subst b
            exact mem_filter.mpr ⟨mem_product.mpr ⟨by simp,by simp⟩,hlt⟩
        rw [hG',card_singleton,H]
      · have hG' : G y={(z,x)} := by
          rw [hG,hxz];ext ⟨a,b⟩
          constructor
          · intro hab
            have H:=mem_filter.mp hab
            have Hs:=mem_product.mp H.1
            simp only [mem_insert,mem_singleton] at Hs
            rcases Hs with ⟨ha|ha,hb|hb⟩ <;> subst a <;> subst b <;> simp_all; linarith
          · intro hab
            have he:=mem_singleton.mp hab
            injection he with ha hb
            subst a;subst b
            exact mem_filter.mpr ⟨mem_product.mpr ⟨by simp,by simp⟩,hlt⟩
        rw [hG',card_singleton,H]
  have hs : (∑ y∈T,(F y).card)=∑ y∈T,(1+(G y).card) := sum_congr rfl hcount
  rw [sum_add_distrib] at hs
  simp only [sum_const,smul_eq_mul,mul_one] at hs
  change S.card=T.card+C.card
  omega

#print axioms double_fiber_card
end
end OddProjectionResearch
