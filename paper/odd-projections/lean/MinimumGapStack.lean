import ArbitraryHeightStack
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace
noncomputable section

/-- If the minimum positive height gap has odd multiplicity, width divided
by this gap forces exactly those collisions, for an arbitrary finite A. -/
theorem odd_min_gap_sum (A K:Finset ℝ) (hA:2≤A.card) (s:ℝ) (hs:0<s)
    (hmin:∀ x∈K,∀ y∈K,x<y → s≤y-x)
    (hodd:Odd (((heightPairs K).filter (fun z=>gap z=s)).card))
    (he:Even (A.card*K.card)) :
    ∃ r:ℝ,0<r ∧ Odd (((A.product K).image (fun z=>z.1+r*z.2)).card) := by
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
    have Hc:=card_le_card hsub
    rw [card_singleton] at Hc;omega
  let r:=(hi-lo)/s
  have hr:0<r:=div_pos (by linarith) hs
  have hrs:r*s=hi-lo:=div_mul_cancel₀ _ (ne_of_gt hs)
  let S:=A.product K
  let f (z:ℝ×ℝ):ℝ:=z.1+r*z.2
  have hinj : ∀ x∈S,∀ y∈S,f x=f y → x.1=y.1 → x=y := by
    intro x _ y _ H H1
    change x.1+r*x.2=y.1+r*y.2 at H
    exact Prod.ext H1 (by apply mul_left_cancel₀ (ne_of_gt hr);linarith)
  have pair (x y:ℝ×ℝ) (hx:x∈S) (hy:y∈S) (H:f x=f y) (hxy:x.1<y.1) :
      x.1=lo ∧ y.1=hi ∧ x.2-y.2=s := by
    have Hx:=mem_product.mp hx
    have Hy:=mem_product.mp hy
    have H1:=min'_le A x.1 Hx.1
    have H2:=le_max' A y.1 Hy.1
    change x.1+r*x.2=y.1+r*y.2 at H
    have hKlt:y.2<x.2:=by by_contra! H';have HH:=mul_le_mul_of_nonneg_left H' hr.le;linarith
    have hKmin:=hmin y.2 Hy.2 x.2 Hx.2 hKlt
    have hL:=mul_le_mul_of_nonneg_left hKmin hr.le
    have he1:x.1=lo:=by linarith
    have he2:y.1=hi:=by linarith
    refine ⟨he1,he2,?_⟩
    apply mul_left_cancel₀ (ne_of_gt hr);nlinarith only [H,hrs,he1,he2]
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
    · have ⟨hxl,hzh,_⟩:=pair x z Hx.1 Hz.1 (Hx.2.trans Hz.2.symm) L
      rcases lt_or_gt_of_ne hwx1 with L'|L'
      · have ⟨_,hxh,_⟩:=pair w x Hw.1 Hx.1 (Hw.2.trans Hx.2.symm) L';linarith
      · have ⟨_,hwh,_⟩:=pair x w Hx.1 Hw.1 (Hx.2.trans Hw.2.symm) L'
        exact hwz1 (hwh.trans hzh.symm)
    · have ⟨hzl,hxh,_⟩:=pair z x Hz.1 Hx.1 (Hz.2.trans Hx.2.symm) L
      rcases lt_or_gt_of_ne hwz1 with L'|L'
      · have ⟨_,hzh,_⟩:=pair w z Hw.1 Hz.1 (Hw.2.trans Hz.2.symm) L';linarith
      · have ⟨_,hwh,_⟩:=pair z w Hz.1 Hw.1 (Hz.2.trans Hw.2.symm) L'
        exact hwx1 (hwh.trans hxh.symm)
  let C:=(S.product S).filter (fun xy=>f xy.1=f xy.2 ∧ xy.1.1<xy.2.1)
  let D:=(heightPairs K).filter (fun z=>gap z=s)
  have hc : C.card=D.card := by
    apply card_bij (fun z _=>(z.2.2,z.1.2))
    · intro z hz
      have H:=mem_filter.mp hz
      have Hs:=mem_product.mp H.1
      have Hx:=mem_product.mp Hs.1
      have Hy:=mem_product.mp Hs.2
      have hp:=pair z.1 z.2 Hs.1 Hs.2 H.2.1 H.2.2
      have Hlt:z.2.2<z.1.2:=by linarith [hp.2.2]
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨Hy.2,Hx.2⟩,Hlt⟩,hp.2.2⟩
    · intro z hz w hw H
      have Hz:=mem_filter.mp hz
      have Hw:=mem_filter.mp hw
      have HZ:=mem_product.mp Hz.1
      have HW:=mem_product.mp Hw.1
      have hZ:=pair z.1 z.2 HZ.1 HZ.2 Hz.2.1 Hz.2.2
      have hW:=pair w.1 w.2 HW.1 HW.2 Hw.2.1 Hw.2.2
      injection H with H2 H1
      exact Prod.ext (Prod.ext (hZ.1.trans hW.1.symm) H1) (Prod.ext (hZ.2.1.trans hW.2.1.symm) H2)
    · intro z hz
      have H:=mem_filter.mp hz
      have H1:=mem_filter.mp H.1
      have H2:=mem_product.mp H1.1
      let w:=((lo,z.2),(hi,z.1))
      have hw:w∈C:=by
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hlo,H2.2⟩,mem_product.mpr ⟨hhi,H2.1⟩⟩,?_,hlt⟩
        have Hgap:z.2-z.1=s:=H.2
        dsimp [f,w];nlinarith only [hrs,congrArg (fun x=>r*x) Hgap]
      exact ⟨w,hw,rfl⟩
  have hC:=double_fiber_card S f Prod.fst hcap hinj
  change S.card=(S.image f).card+C.card at hC
  rw [hc] at hC
  have he' : Even S.card := by change Even (A.product K).card;exact (card_product A K) ▸ he
  obtain ⟨a,ha⟩:=he'
  obtain ⟨b,hb⟩:=hodd
  refine ⟨r,hr,?_⟩
  change Odd (S.image f).card
  change D.card=2*b+1 at hb
  exact ⟨a-b-1,by omega⟩

/-- Arbitrary planar seed, no restriction on collinear triples, whenever
its height set has an odd number of minimum positive gaps. -/
theorem oddProjectionMinimumGapStack (P:Finset (ℝ×ℝ)) (K:Finset ℝ) (hp:P.Nonempty) (hK:K.Nonempty)
    (s:ℝ) (hs:0<s) (hmin:∀ x∈K,∀ y∈K,x<y→s≤y-x)
    (hodd:Odd (((heightPairs K).filter (fun z=>gap z=s)).card)) :
    let S:=(P.product K).image (fun z=> (!₂[z.1.1,z.1.2,z.2] : P3))
    ∃ u:P3,u≠0 ∧ Odd (S.image (fun p=>inner ℝ p u)).card := by
  classical
  obtain ⟨t,ht⟩:=finite_planar_linear_injective P
  let l (p:ℝ×ℝ):ℝ:=p.1+t*p.2
  let A:=P.image l
  have hAc:A.card=P.card:=card_image_of_injOn ht
  rcases Nat.even_or_odd P.card with he|ho
  · have hA:2≤A.card:=by rw [hAc];have HP:=card_pos.mpr hp;obtain ⟨k,hk⟩:=he;omega
    obtain ⟨r,hr,hOdd⟩:=odd_min_gap_sum A K hA s hs hmin hodd (by rw [hAc];exact he.mul_right K.card)
    let u:P3:=!₂[1,t,r]
    have hu:u≠0:=by intro H;have H':=congrArg (fun v:P3=>v 0) H;norm_num [u] at H'
    have hinner (z:(ℝ×ℝ)×ℝ) : inner ℝ (!₂[z.1.1,z.1.2,z.2] : P3) u=l z.1+r*z.2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct];simp [u,dotProduct,Fin.sum_univ_three,l]
    refine ⟨u,hu,?_⟩
    rw [image_image]
    have H:(fun z:(ℝ×ℝ)×ℝ=>inner ℝ (!₂[z.1.1,z.1.2,z.2] : P3) u)=(fun z=>l z.1+r*z.2):=funext hinner
    simp only [Function.comp_def,H]
    have Himg:(P.product K).image (fun z=>l z.1+r*z.2)=(A.product K).image (fun z=>z.1+r*z.2) := by
      ext x;constructor
      · intro hx;obtain ⟨⟨p,h⟩,H,hx⟩:=mem_image.mp hx
        have H1:=mem_product.mp H
        exact mem_image.mpr ⟨(l p,h),mem_product.mpr ⟨mem_image.mpr ⟨p,H1.1,rfl⟩,H1.2⟩,hx⟩
      · intro hx;obtain ⟨⟨a,h⟩,H,hx⟩:=mem_image.mp hx
        have H1:=mem_product.mp H
        obtain ⟨p,hp',rfl⟩:=mem_image.mp H1.1
        exact mem_image.mpr ⟨(p,h),mem_product.mpr ⟨hp',H1.2⟩,hx⟩
    rw [Himg];exact hOdd
  · let u:P3:=!₂[1,t,0]
    have hu:u≠0:=by intro H;have H':=congrArg (fun v:P3=>v 0) H;norm_num [u] at H'
    have hinner (z:(ℝ×ℝ)×ℝ) : inner ℝ (!₂[z.1.1,z.1.2,z.2] : P3) u=l z.1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct];simp [u,dotProduct,Fin.sum_univ_three,l]
    refine ⟨u,hu,?_⟩
    rw [image_image]
    have H:(fun z:(ℝ×ℝ)×ℝ=>inner ℝ (!₂[z.1.1,z.1.2,z.2] : P3) u)=(fun z=>l z.1):=funext hinner
    simp only [Function.comp_def,H]
    have heq:(P.product K).image (fun z=>l z.1)=A:=by
      ext x;constructor
      · intro hx;obtain ⟨⟨p,h⟩,H,hx⟩:=mem_image.mp hx
        exact mem_image.mpr ⟨p,(mem_product.mp H).1,hx⟩
      · intro hx;obtain ⟨p,hp',hx⟩:=mem_image.mp hx
        obtain ⟨h,hh⟩:=hK
        exact mem_image.mpr ⟨(p,h),mem_product.mpr ⟨hp',hh⟩,hx⟩
    rw [heq,hAc];exact ho

#print axioms odd_min_gap_sum
#print axioms oddProjectionMinimumGapStack
end
end OddProjectionResearch
