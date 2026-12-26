import FinitePlanarProjection
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace
noncomputable section

def noThreeCollinear (P:Finset (ℝ×ℝ)) : Prop :=
  ∀ x∈P,∀ y∈P,∀ z∈P,x≠y → x≠z → y≠z →
    (y.1-x.1)*(z.2-x.2)-(y.2-x.2)*(z.1-x.1)≠0

/-- A finite planar seed without collinear triples, copied at any finite
set of at least two distinct heights, has an odd scalar projection.
No regular spacing or equality of parity of the layers is required. -/
theorem oddProjectionArbitraryHeightStack (P:Finset (ℝ×ℝ)) (K:Finset ℝ)
    (hp:P.Nonempty) (hK:2≤K.card) (hNo:noThreeCollinear P) :
    let S:=(P.product K).image (fun z=> (!₂[z.1.1,z.1.2,z.2] : P3))
    ∃ u:P3,u≠0 ∧ Odd (S.image (fun p=>inner ℝ p u)).card := by
  classical
  obtain ⟨t,ht⟩:=finite_planar_linear_injective P
  let l (p:ℝ×ℝ):ℝ:=p.1+t*p.2
  let A:=P.image l
  have hA:A.Nonempty:=hp.image _
  have hAc:A.card=P.card:=card_image_of_injOn ht
  rcases Nat.even_or_odd P.card with he|ho
  · let lo:=A.min' hA
    let hi:=A.max' hA
    have hlo:lo∈A:=min'_mem A hA
    have hhi:hi∈A:=max'_mem A hA
    obtain ⟨p,hp',hpl⟩:=mem_image.mp hlo
    obtain ⟨q,hq',hqh⟩:=mem_image.mp hhi
    have hlt:lo<hi:=by
      by_contra! H
      have hsub:A⊆{lo}:=by
        intro x hx
        have h1:=min'_le A x hx
        have h2:=le_max' A x hx
        exact mem_singleton.mpr (by linarith)
      have h:=card_le_card hsub
      rw [card_singleton,hAc] at h
      have hpos:=card_pos.mpr hp
      obtain ⟨k,hk⟩:=he
      omega
    let ex:=q.1-p.1
    let ey:=q.2-p.2
    let M (z:ℝ×ℝ):ℝ×ℝ:=(l z,ex*z.2-ey*z.1)
    let Q:=P.image M
    have hM : Set.InjOn M (P:Set (ℝ×ℝ)) := by
      intro x hx y hy H
      exact ht hx hy (congrArg Prod.fst H)
    have hQc:Q.card=P.card:=card_image_of_injOn hM
    have hcap (y:ℝ) : (Q.filter (fun z=>z.2=y)).card≤2 := by
      let R:=Q.filter (fun z=>z.2=y)
      by_contra! H
      change 2<R.card at H
      obtain ⟨x,hx,z,hz,hxz⟩:=one_lt_card.mp (show 1<R.card by omega)
      obtain ⟨w,hw,hwn⟩:=exists_mem_notMem_of_card_lt_card (show ({x,z}:Finset (ℝ×ℝ)).card<R.card from lt_of_le_of_lt card_le_two H)
      have hwx:w≠x:=by intro h;apply hwn;simp [h]
      have hwz:w≠z:=by intro h;apply hwn;simp [h]
      have hx' := mem_filter.mp hx
      have hz' := mem_filter.mp hz
      have hw' := mem_filter.mp hw
      obtain ⟨x0,hx0,hxM⟩:=mem_image.mp hx'.1
      obtain ⟨z0,hz0,hzM⟩:=mem_image.mp hz'.1
      obtain ⟨w0,hw0,hwM⟩:=mem_image.mp hw'.1
      have hxz0:x0≠z0:=fun h=>hxz (by rw [←hxM,←hzM,h])
      have hxw0:x0≠w0:=fun h=>hwx (by rw [←hwM,←hxM,←h])
      have hzw0:z0≠w0:=fun h=>hwz (by rw [←hwM,←hzM,←h])
      have Hx : ex*x0.2-ey*x0.1=y:=by rw [←hxM] at hx';exact hx'.2
      have Hz : ex*z0.2-ey*z0.1=y:=by rw [←hzM] at hz';exact hz'.2
      have Hw : ex*w0.2-ey*w0.1=y:=by rw [←hwM] at hw';exact hw'.2
      have H1:ex*(z0.2-x0.2)-ey*(z0.1-x0.1)=0:=by linarith
      have H2:ex*(w0.2-x0.2)-ey*(w0.1-x0.1)=0:=by linarith
      apply hNo x0 hx0 z0 hz0 w0 hw0 hxz0 hxw0 hzw0
      by_cases hex:ex=0
      · have hey:ey≠0:=by
          intro H
          dsimp [ex] at hex;dsimp [ey] at H
          have Hpq:p=q:=Prod.ext (by linarith) (by linarith)
          rw [Hpq] at hpl;rw [hqh] at hpl;linarith
        have Hx':z0.1-x0.1=0:=by
          apply mul_left_cancel₀ hey
          rw [hex] at H1;rw [mul_zero];linarith
        have Hw':w0.1-x0.1=0:=by
          apply mul_left_cancel₀ hey
          rw [hex] at H2;rw [mul_zero];linarith
        rw [Hx',Hw'];ring
      · apply mul_left_cancel₀ hex
        rw [mul_zero]
        linear_combination (z0.1-x0.1)*H2-(w0.1-x0.1)*H1
    let D:=horizontalPairs Q
    let W:=hi-lo
    have hpM:M p∈Q:=mem_image.mpr ⟨p,hp',rfl⟩
    have hqM:M q∈Q:=mem_image.mpr ⟨q,hq',rfl⟩
    have hpqY:(M p).2=(M q).2:=by dsimp [M,ex,ey];ring
    have hpqX:(M p).1<(M q).1:=by change l p<l q;rw [hpl,hqh];exact hlt
    have hPair:(M p,M q)∈D:=mem_filter.mpr ⟨mem_product.mpr ⟨hpM,hqM⟩,hpqY,hpqX⟩
    have hDisp:displacement (M p,M q)=W:=by change l q-l p=hi-lo;rw [hpl,hqh]
    have hUnique:(D.filter (fun z=>displacement z=W))={(M p,M q)}:=by
      ext ⟨x,z⟩
      constructor
      · intro H
        have H1:=mem_filter.mp H
        have H2:=mem_product.mp (mem_filter.mp H1.1).1
        obtain ⟨x0,hx0,hxM⟩:=mem_image.mp H2.1
        obtain ⟨z0,hz0,hzM⟩:=mem_image.mp H2.2
        have h1:=min'_le A (l x0) (mem_image.mpr ⟨x0,hx0,rfl⟩)
        have h2:=le_max' A (l z0) (mem_image.mpr ⟨z0,hz0,rfl⟩)
        have hD':l z0-l x0=hi-lo:=by
          change M x0=x at hxM
          change M z0=z at hzM
          have Hgap : z.1-x.1=hi-lo:=H1.2
          rw [←hxM,←hzM] at Hgap;exact Hgap
        have hxEq:x0=p:=ht hx0 hp' (by change l x0=l p;rw [hpl];linarith)
        have hzEq:z0=q:=ht hz0 hq' (by change l z0=l q;rw [hqh];linarith)
        exact mem_singleton.mpr (Prod.ext (by rw [←hxM,hxEq]) (by rw [←hzM,hzEq]))
      · intro H
        have H':=mem_singleton.mp H
        cases H'
        exact mem_filter.mpr ⟨hPair,hDisp⟩
    have hdisp:∃ a∈D.image displacement, Odd ((D.filter (fun z=>displacement z=a)).card):=⟨W,mem_image.mpr ⟨(M p,M q),hPair,hDisp⟩,by rw [hUnique,card_singleton];decide⟩
    obtain ⟨r,hr,hOdd⟩:=odd_horizontal_stack_levels Q K hK hcap hdisp (by rw [hQc];exact he.mul_right K.card)
    have hImage : ((Q.product K).image (fun z=>(z.1.2,z.1.1+r*z.2)))=
        ((P.product K).image (fun z=>(-ey*z.1.1+ex*z.1.2,1*z.1.1+t*z.1.2+r*z.2))) := by
      ext v
      constructor
      · intro H
        obtain ⟨⟨x,h⟩,H,hf⟩:=mem_image.mp H
        have H1:=mem_product.mp H
        obtain ⟨x0,hx0,rfl⟩:=mem_image.mp H1.1
        refine mem_image.mpr ⟨(x0,h),mem_product.mpr ⟨hx0,H1.2⟩,?_⟩
        rw [←hf];dsimp [M,l];apply Prod.ext <;> ring
      · intro H
        obtain ⟨⟨x,h⟩,H,hf⟩:=mem_image.mp H
        have H1:=mem_product.mp H
        refine mem_image.mpr ⟨(M x,h),mem_product.mpr ⟨mem_image.mpr ⟨x,H1.1,rfl⟩,H1.2⟩,?_⟩
        rw [←hf];dsimp [M,l];apply Prod.ext <;> ring
    rw [hImage] at hOdd
    exact odd_stack_from_adapted_levels P K 1 t (-ey) ex r hr hOdd
  · let u:P3:=!₂[1,t,0]
    have hu:u≠0:=by intro H;have H':=congrArg (fun v:P3=>v 0) H;norm_num [u] at H'
    have hinner (z:(ℝ×ℝ)×ℝ) : inner ℝ (!₂[z.1.1,z.1.2,z.2] : P3) u=l z.1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct];simp [u,dotProduct,Fin.sum_univ_three,l]
    refine ⟨u,hu,?_⟩
    rw [image_image]
    have H : (fun z:(ℝ×ℝ)×ℝ=>inner ℝ (!₂[z.1.1,z.1.2,z.2] : P3) u)=(fun z=>l z.1):=funext hinner
    simp only [Function.comp_def,H]
    have heq:(P.product K).image (fun z=>l z.1)=A:=by
      ext x
      constructor
      · intro hx;obtain ⟨⟨p,h⟩,H,hx⟩:=mem_image.mp hx
        exact mem_image.mpr ⟨p,(mem_product.mp H).1,hx⟩
      · intro hx;obtain ⟨p,hp',hx⟩:=mem_image.mp hx
        obtain ⟨h,hh⟩:=card_pos.mp (show 0<K.card by omega)
        exact mem_image.mpr ⟨(p,h),mem_product.mpr ⟨hp',hh⟩,hx⟩
    rw [heq,hAc];exact ho

#print axioms oddProjectionArbitraryHeightStack
end
end OddProjectionResearch
