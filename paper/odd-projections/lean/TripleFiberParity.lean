import TwoClusterStack
namespace OddProjectionResearch
open Finset
noncomputable section

/-- For an injective real key on a finite set, the number of strictly
ordered pairs is half the number of ordered distinct pairs. -/
theorem increasing_pairs_card {α:Type*} [DecidableEq α] (F:Finset α) (key:α→ℝ)
    (hk:Set.InjOn key (F:Set α)) :
    2*((F.product F).filter (fun p=>key p.1<key p.2)).card+F.card=F.card^2 := by
  classical
  let P:=(F.product F).filter (fun p=>key p.1<key p.2)
  let Q:=(F.product F).filter (fun p=>key p.2<key p.1)
  let D:=F.image (fun x=>(x,x))
  have hPQ:Disjoint P Q:=by
    rw [disjoint_left]
    intro p hp hq
    exact (not_lt_of_ge (le_of_lt (mem_filter.mp hp).2)) (mem_filter.mp hq).2
  have hPD:Disjoint (P∪Q) D:=by
    rw [disjoint_left]
    intro p hp hd
    obtain ⟨x,hx,hxp⟩:=mem_image.mp hd
    change (x,x)=p at hxp
    subst p
    rcases mem_union.mp hp with h|h <;> exact (lt_irrefl _) (mem_filter.mp h).2
  have hAll:P∪Q∪D=F.product F:=by
    ext ⟨x,y⟩
    constructor
    · intro h
      rcases mem_union.mp h with H|H
      · rcases mem_union.mp H with H|H
        · exact (mem_filter.mp H).1
        · exact (mem_filter.mp H).1
      · obtain ⟨z,hz,he⟩:=mem_image.mp H
        have hx:z=x:=congrArg Prod.fst he
        have hy:z=y:=congrArg Prod.snd he
        exact mem_product.mpr ⟨hx ▸ hz,hy ▸ hz⟩
    · intro h
      rcases lt_trichotomy (key x) (key y) with L|L|L
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,L⟩))
      · have H:=mem_product.mp h
        have hxy:x=y:=hk H.1 H.2 L
        subst y
        exact mem_union_right _ (mem_image.mpr ⟨x,H.1,rfl⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,L⟩))
  have hcard:P.card=Q.card:=by
    apply card_bij (fun x _=>x.swap)
    · intro p hp
      have H:=mem_filter.mp hp
      have HH:=mem_product.mp H.1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨HH.2,HH.1⟩,H.2⟩
    · intro a _ b _ H
      exact congrArg Prod.swap H
    · intro p hp
      have H:=mem_filter.mp hp
      have HH:=mem_product.mp H.1
      exact ⟨p.swap,mem_filter.mpr ⟨mem_product.mpr ⟨HH.2,HH.1⟩,H.2⟩,rfl⟩
  have hd:D.card=F.card:=card_image_of_injective F (fun x y H=>congrArg Prod.fst H)
  have hC:=congrArg Finset.card hAll
  rw [card_union_of_disjoint hPD,card_union_of_disjoint hPQ,←hcard,hd] at hC
  have hprod:(F.product F).card=F.card*F.card:=card_product F F
  rw [hprod] at hC
  change 2*P.card+F.card=F.card^2
  rw [pow_two];omega

/-- Exact cardinality accounting for fibers with size at most three.
Pairs count once for each increasing key; triple fibers add one correction. -/
theorem triple_fiber_card {α β:Type*} [DecidableEq α] [DecidableEq β]
    (S:Finset α) (f:α→β) (key:α→ℝ)
    (hcap:∀ y∈S.image f,(S.filter (fun x=>f x=y)).card≤3)
    (hinj:∀ x∈S,∀ y∈S,f x=f y→key x=key y→x=y) :
    S.card+((S.image f).filter (fun y=>(S.filter (fun x=>f x=y)).card=3)).card=
      (S.image f).card+((S.product S).filter (fun xy=>f xy.1=f xy.2 ∧ key xy.1<key xy.2)).card := by
  classical
  let T:=S.image f
  let C:=(S.product S).filter (fun xy=>f xy.1=f xy.2 ∧ key xy.1<key xy.2)
  let F (y:β):=S.filter (fun x=>f x=y)
  let G (y:β):=C.filter (fun xy=>f xy.1=y)
  let Z:=T.filter (fun y=>(F y).card=3)
  have hS:S.card=∑ y∈T,(F y).card:=card_eq_sum_card_fiberwise (fun x hx=>mem_image.mpr ⟨x,hx,rfl⟩)
  have hC:C.card=∑ y∈T,(G y).card:=card_eq_sum_card_fiberwise (fun xy hxy=>mem_image.mpr ⟨xy.1,(mem_product.mp (mem_filter.mp hxy).1).1,rfl⟩)
  have hG (y:β):G y=((F y).product (F y)).filter (fun xy=>key xy.1<key xy.2):=by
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
  have hcount (y:β) (hy:y∈T):(F y).card+(if (F y).card=3 then 1 else 0)=1+(G y).card:=by
    have hp:0<(F y).card:=by
      obtain ⟨x,hx,hf⟩:=mem_image.mp hy
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hf⟩⟩
    have hc:=hcap y hy
    have hk:Set.InjOn key (F y:Set α):=by
      intro x hx z hz H
      have Hx:=mem_filter.mp (show x∈F y from hx)
      have Hz:=mem_filter.mp (show z∈F y from hz)
      exact hinj x Hx.1 z Hz.1 (Hx.2.trans Hz.2.symm) H
    have H:=increasing_pairs_card (F y) key hk
    rw [←hG] at H
    change (F y).card≤3 at hc
    have hc':(F y).card=1∨(F y).card=2∨(F y).card=3:=by omega
    rcases hc' with E|E|E <;> rw [E] at H ⊢ <;> norm_num at H ⊢ <;> omega
  have hs:(∑ y∈T,((F y).card+(if (F y).card=3 then 1 else 0)))=∑ y∈T,(1+(G y).card):=sum_congr rfl hcount
  rw [sum_add_distrib,sum_add_distrib] at hs
  have hz:(∑ y∈T,if (F y).card=3 then (1:ℕ) else 0)=Z.card:=by
    rw [←sum_filter];simp [Z]
  rw [hz,←hS,←hC] at hs
  simp only [sum_const,smul_eq_mul,mul_one] at hs
  change S.card+Z.card=T.card+C.card
  omega

#print axioms increasing_pairs_card
#print axioms triple_fiber_card
end
end OddProjectionResearch
