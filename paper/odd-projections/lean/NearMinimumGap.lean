import MinimumGapStack
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace
noncomputable section

/-- The ratio at the maximum odd A-gap and minimum odd B-gap has odd
match multiplicity. This version keeps those gaps explicit. -/
theorem odd_fixed_gap_ratio (A B:Finset ℝ) (m n:ℝ→ℕ) (a b:ℝ)
    (ha:a∈A) (hb:b∈B) (hap:0<a) (hbp:0<b)
    (hao:Odd (m a)) (hbo:Odd (n b))
    (hamax:∀ x∈A, Odd (m x) → x≤a)
    (hbmin:∀ y∈B, Odd (n y) → b≤y) :
    Odd (∑ z∈A.product B,if z.1=(a/b)*z.2 then m z.1*n z.2 else 0) := by
  classical
  let r:=a/b
  have hr:0<r:=div_pos hap hbp
  let w (z:ℝ×ℝ):ℕ:=if z.1=r*z.2 then m z.1*n z.2 else 0
  have hmatch:a=r*b:=by dsimp [r];field_simp
  have hwodd:Odd (w (a,b)):=by dsimp [w];rw [ite_eq_left hmatch];exact hao.mul hbo
  have hmem:(a,b)∈A.product B:=mem_product.mpr ⟨ha,hb⟩
  have heven:∀ z∈(A.product B).erase (a,b),Even (w z):=by
    intro ⟨x,y⟩ hz
    have hz' := mem_erase.mp hz
    have hxy := mem_product.mp hz'.2
    rcases Nat.even_or_odd (w (x,y)) with H|H
    · exact H
    · exfalso
      by_cases Hxy:x=r*y
      · have ho:Odd (m x*n y):=by simpa [w,Hxy] using H
        have hOO:=Nat.odd_mul.mp ho
        have hxle:=hamax x hxy.1 hOO.1
        have hyle:=hbmin y hxy.2 hOO.2
        have hEq:b=y:=by
          by_contra Hne
          have Hmul:=mul_lt_mul_of_pos_left (lt_of_le_of_ne hyle Hne) hr
          linarith
        have hxEq:x=a:=by rw [Hxy,←hEq,←hmatch]
        exact hz'.1 (Prod.ext hxEq hEq.symm)
      · simp [w,Hxy] at H
  have aux (S:Finset (ℝ×ℝ)) (hS:∀ z∈S,Even (w z)):Even (∑ z∈S,w z):=by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert z S hz ih =>
      rw [sum_insert hz]
      exact (hS z (mem_insert_self _ _)).add (ih (fun y hy=>hS y (mem_insert_of_mem hy)))
  have hsum:=aux ((A.product B).erase (a,b)) heven
  change Odd (∑ z∈A.product B,w z)
  rw [←sum_erase_add _ _ hmem]
  exact hsum.add_odd hwodd

/-- Any finite real set's width is its unique largest gap. -/
theorem width_gap_card (A:Finset ℝ) (hA:2≤A.card) :
    ∃ W:ℝ,0<W ∧ W∈(heightPairs A).image gap ∧
      ((heightPairs A).filter (fun z=>gap z=W)).card=1 ∧
      (∀ x∈A,∀ y∈A,y-x≤W) := by
  classical
  have hn:A.Nonempty:=card_pos.mp (by omega)
  let lo:=A.min' hn
  let hi:=A.max' hn
  have hlo:lo∈A:=min'_mem A hn
  have hhi:hi∈A:=max'_mem A hn
  have hlt:lo<hi:=by
    by_contra! H
    have hsub:A⊆{lo}:=by
      intro x hx
      have h1:=min'_le A x hx
      have h2:=le_max' A x hx
      exact mem_singleton.mpr (by linarith)
    have h:=card_le_card hsub
    rw [card_singleton] at h;omega
  let W:=hi-lo
  have hpair:(lo,hi)∈heightPairs A:=mem_filter.mpr ⟨mem_product.mpr ⟨hlo,hhi⟩,hlt⟩
  refine ⟨W,by dsimp [W];linarith,mem_image.mpr ⟨(lo,hi),hpair,rfl⟩,?_,?_⟩
  · have he:(heightPairs A).filter (fun z=>gap z=W)={(lo,hi)}:=by
      ext ⟨x,y⟩
      constructor
      · intro H
        have H1:=mem_filter.mp H
        have H2:=mem_product.mp (mem_filter.mp H1.1).1
        have h1:=min'_le A x H2.1
        have h2:=le_max' A y H2.2
        have hh:y-x=hi-lo:=H1.2
        exact mem_singleton.mpr (Prod.ext (by linarith) (by linarith))
      · intro H
        have h:=mem_singleton.mp H
        cases h
        exact mem_filter.mpr ⟨hpair,rfl⟩
    rw [he,card_singleton]
  · intro x hx y hy
    have h1:=min'_le A x hx
    have h2:=le_max' A y hy
    dsimp [W];linarith

/-- If the least odd-multiplicity positive B-gap is less than twice a
lower bound for all positive B-gaps, the scaled sumset has odd cardinal.
The minimum gap itself can have even multiplicity. -/
theorem odd_near_min_gap_sum (A K:Finset ℝ) (hA:2≤A.card) (s b:ℝ) (_hs:0<s)
    (hmin:∀ x∈K,∀ y∈K,x<y → s≤y-x)
    (hb:b∈(heightPairs K).image gap) (hbo:Odd (((heightPairs K).filter (fun z=>gap z=b)).card))
    (hbmin:∀ g∈(heightPairs K).image gap,Odd (((heightPairs K).filter (fun z=>gap z=g)).card)→ b≤g)
    (hnear:b<2*s) (he:Even (A.card*K.card)) :
    ∃ r:ℝ,0<r ∧ Odd (((A.product K).image (fun z=>z.1+r*z.2)).card) := by
  classical
  obtain ⟨W,hW,hWmem,hWcard,hwidth⟩:=width_gap_card A hA
  have hbp:0<b:=by obtain ⟨z,hz,rfl⟩:=mem_image.mp hb;have H: z.1<z.2:=(mem_filter.mp hz).2;dsimp [gap];linarith
  let r:=W/b
  have hr:0<r:=div_pos hW hbp
  have hrb:r*b=W:=div_mul_cancel₀ _ (ne_of_gt hbp)
  have hspan:W<2*(r*s):=by have H:=mul_lt_mul_of_pos_left hnear hr;nlinarith only [hrb,H]
  let X:=heightPairs A
  let Y:=heightPairs K
  have hodd:=odd_fixed_gap_ratio (X.image gap) (Y.image gap)
    (fun a=>(X.filter (fun z=>gap z=a)).card) (fun b=>(Y.filter (fun z=>gap z=b)).card)
    W b hWmem hb hW hbp (by rw [hWcard];decide) hbo
    (by intro x hx _;obtain ⟨z,hz,rfl⟩:=mem_image.mp hx;have H:=mem_product.mp (mem_filter.mp hz).1;exact hwidth _ H.1 _ H.2) hbmin
  let S:=A.product K
  let f (z:ℝ×ℝ):ℝ:=z.1+r*z.2
  have hinj : ∀ x∈S,∀ y∈S,f x=f y → x.1=y.1 → x=y := by
    intro x _ y _ H H1
    change x.1+r*x.2=y.1+r*y.2 at H
    exact Prod.ext H1 (by apply mul_left_cancel₀ (ne_of_gt hr);linarith)
  have sep (x y:ℝ×ℝ) (hx:x∈S) (hy:y∈S) (H:f x=f y) (hxy:x.1<y.1) : r*s≤y.1-x.1 := by
    have Hx:=mem_product.mp hx
    have Hy:=mem_product.mp hy
    change x.1+r*x.2=y.1+r*y.2 at H
    have hKlt:y.2<x.2:=by by_contra! H';have HH:=mul_le_mul_of_nonneg_left H' hr.le;linarith
    have hL:=mul_le_mul_of_nonneg_left (hmin y.2 Hy.2 x.2 Hx.2 hKlt) hr.le
    nlinarith only [H,hL]
  have no3 (x y z:ℝ×ℝ) (hx:x∈S) (hy:y∈S) (hz:z∈S) (H1:f x=f y) (H2:f y=f z)
      (hxy:x.1<y.1) (hyz:y.1<z.1):False:=by
    have L1:=sep x y hx hy H1 hxy
    have L2:=sep y z hy hz H2 hyz
    have L3:=hwidth x.1 (mem_product.mp hx).1 z.1 (mem_product.mp hz).1
    linarith
  have hcap (y:ℝ) (_:y∈S.image f) : (S.filter (fun x=>f x=y)).card≤2 := by
    let F:=S.filter (fun x=>f x=y)
    by_contra! H
    change 2<F.card at H
    obtain ⟨x,hx,z,hz,hxz⟩:=one_lt_card.mp (show 1<F.card by omega)
    obtain ⟨w,hw,hwne⟩:=exists_mem_notMem_of_card_lt_card (show ({x,z}:Finset (ℝ×ℝ)).card<F.card from lt_of_le_of_lt card_le_two H)
    have hwx:w≠x:=by intro h;apply hwne;simp [h]
    have hwz:w≠z:=by intro h;apply hwne;simp [h]
    have Hx:=mem_filter.mp hx
    have Hz:=mem_filter.mp hz
    have Hw:=mem_filter.mp hw
    have hxz1 : x.1≠z.1:=fun H=>hxz (hinj x Hx.1 z Hz.1 (Hx.2.trans Hz.2.symm) H)
    have hwx1 : w.1≠x.1:=fun H=>hwx (hinj w Hw.1 x Hx.1 (Hw.2.trans Hx.2.symm) H)
    have hwz1 : w.1≠z.1:=fun H=>hwz (hinj w Hw.1 z Hz.1 (Hw.2.trans Hz.2.symm) H)
    rcases lt_or_gt_of_ne hxz1 with L|L
    · rcases lt_or_gt_of_ne hwx1 with L'|L'
      · exact no3 w x z Hw.1 Hx.1 Hz.1 (Hw.2.trans Hx.2.symm) (Hx.2.trans Hz.2.symm) L' L
      · rcases lt_or_gt_of_ne hwz1 with L''|L''
        · exact no3 x w z Hx.1 Hw.1 Hz.1 (Hx.2.trans Hw.2.symm) (Hw.2.trans Hz.2.symm) L' L''
        · exact no3 x z w Hx.1 Hz.1 Hw.1 (Hx.2.trans Hz.2.symm) (Hz.2.trans Hw.2.symm) L L''
    · rcases lt_or_gt_of_ne hwz1 with L'|L'
      · exact no3 w z x Hw.1 Hz.1 Hx.1 (Hw.2.trans Hz.2.symm) (Hz.2.trans Hx.2.symm) L' L
      · rcases lt_or_gt_of_ne hwx1 with L''|L''
        · exact no3 z w x Hz.1 Hw.1 Hx.1 (Hz.2.trans Hw.2.symm) (Hw.2.trans Hx.2.symm) L' L''
        · exact no3 z x w Hz.1 Hx.1 Hw.1 (Hz.2.trans Hx.2.symm) (Hx.2.trans Hw.2.symm) L L''
  let C:=(S.product S).filter (fun xy=>f xy.1=f xy.2 ∧ xy.1.1<xy.2.1)
  let D:=(X.product Y).filter (fun z=>gap z.1=r*gap z.2)
  have hCD:C.card=D.card:=by
    apply card_bij (fun z _=>((z.1.1,z.2.1),(z.2.2,z.1.2)))
    · intro z hz
      have H:=mem_filter.mp hz
      have Hs:=mem_product.mp H.1
      have Hx:=mem_product.mp Hs.1
      have Hy:=mem_product.mp Hs.2
      have H2:z.1.1+r*z.1.2=z.2.1+r*z.2.2:=H.2.1
      have H3:z.1.1<z.2.1:=H.2.2
      have H4:z.2.2<z.1.2:=by by_contra! H';have HH:=mul_le_mul_of_nonneg_left H' hr.le;linarith
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨Hx.1,Hy.1⟩,H3⟩,mem_filter.mpr ⟨mem_product.mpr ⟨Hy.2,Hx.2⟩,H4⟩⟩,by dsimp [gap];linarith⟩
    · intro a _ b _ H
      exact Prod.ext (Prod.ext (congrArg (fun z=>z.1.1) H) (congrArg (fun z=>z.2.2) H)) (Prod.ext (congrArg (fun z=>z.1.2) H) (congrArg (fun z=>z.2.1) H))
    · intro z hz
      have H:=mem_filter.mp hz
      have Hxy:=mem_product.mp H.1
      have HX:=mem_filter.mp Hxy.1
      have HY:=mem_filter.mp Hxy.2
      have Hx:=mem_product.mp HX.1
      have Hy:=mem_product.mp HY.1
      let a:=((z.1.1,z.2.2),(z.1.2,z.2.1))
      have HxY:a∈C:=by
        apply mem_filter.mpr
        refine ⟨mem_product.mpr ⟨mem_product.mpr ⟨Hx.1,Hy.2⟩,mem_product.mpr ⟨Hx.2,Hy.1⟩⟩,?_,HX.2⟩
        have HE:=H.2;dsimp [gap] at HE
        dsimp [a,f];linarith
      exact ⟨a,HxY,rfl⟩
  have hD:Odd D.card:=by
    rw [show D.card=∑ v∈(X.image gap).product (Y.image gap),if v.1=r*v.2 then (X.filter (fun z=>gap z=v.1)).card*(Y.filter (fun z=>gap z=v.2)).card else 0 from gap_pair_count X Y gap gap r]
    exact hodd
  have hCount:=double_fiber_card S f Prod.fst hcap hinj
  change S.card=(S.image f).card+C.card at hCount
  rw [hCD] at hCount
  have hS:Even S.card:=by change Even (A.product K).card;exact (card_product A K) ▸ he
  obtain ⟨a,ha⟩:=hS
  obtain ⟨b',hb'⟩:=hD
  refine ⟨r,hr,?_⟩
  change Odd (S.image f).card
  exact ⟨a-b'-1,by omega⟩

#print axioms odd_fixed_gap_ratio
#print axioms width_gap_card
#print axioms odd_near_min_gap_sum
end
end OddProjectionResearch
