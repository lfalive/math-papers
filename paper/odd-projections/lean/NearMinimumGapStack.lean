import NearMinimumGap
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace
noncomputable section

theorem oddProjectionNearMinimumGapStack (P:Finset (ℝ×ℝ)) (K:Finset ℝ) (hp:P.Nonempty) (hK:K.Nonempty)
    (s b:ℝ) (hs:0<s) (hmin:∀ x∈K,∀ y∈K,x<y→s≤y-x)
    (hb:b∈(heightPairs K).image gap) (hodd:Odd (((heightPairs K).filter (fun z=>gap z=b)).card))
    (hbmin:∀ g∈(heightPairs K).image gap,Odd (((heightPairs K).filter (fun z=>gap z=g)).card)→ b≤g)
    (hnear:b<2*s) :
    let S:=(P.product K).image (fun z=> (!₂[z.1.1,z.1.2,z.2] : P3))
    ∃ u:P3,u≠0 ∧ Odd (S.image (fun p=>inner ℝ p u)).card := by
  classical
  obtain ⟨t,ht⟩:=finite_planar_linear_injective P
  let l (p:ℝ×ℝ):ℝ:=p.1+t*p.2
  let A:=P.image l
  have hAc:A.card=P.card:=card_image_of_injOn ht
  rcases Nat.even_or_odd P.card with he|ho
  · have hA:2≤A.card:=by rw [hAc];have HP:=card_pos.mpr hp;obtain ⟨k,hk⟩:=he;omega
    obtain ⟨r,hr,hOdd⟩:=odd_near_min_gap_sum A K hA s b hs hmin hb hodd hbmin hnear (by rw [hAc];exact he.mul_right K.card)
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


#print axioms oddProjectionNearMinimumGapStack
end
end OddProjectionResearch
