import NearMinimumGapStack
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace
noncomputable section

/-- Only one odd-multiplicity positive gap smaller than twice the minimum
gap is needed: choose the least odd gap internally. -/
theorem oddProjectionSomeNearGapStack (P:Finset (ℝ×ℝ)) (K:Finset ℝ)
    (hp:P.Nonempty) (hK:K.Nonempty) (s:ℝ) (hs:0<s)
    (hmin:∀ x∈K,∀ y∈K,x<y→s≤y-x)
    (hex:∃ b∈(heightPairs K).image gap,b<2*s ∧ Odd (((heightPairs K).filter (fun z=>gap z=b)).card)) :
    let S:=(P.product K).image (fun z=> (!₂[z.1.1,z.1.2,z.2] : P3))
    ∃ u:P3,u≠0 ∧ Odd (S.image (fun p=>inner ℝ p u)).card := by
  classical
  obtain ⟨b,hb,hb2,hbodd⟩:=hex
  let T:=((heightPairs K).image gap).filter (fun g=>Odd (((heightPairs K).filter (fun z=>gap z=g)).card))
  have hbT:b∈T:=mem_filter.mpr ⟨hb,hbodd⟩
  have hT:T.Nonempty:=⟨b,hbT⟩
  let g:=T.min' hT
  have hg:=mem_filter.mp (min'_mem T hT)
  have hg2:g<2*s:=(min'_le T b hbT).trans_lt hb2
  exact oddProjectionNearMinimumGapStack P K hp hK s g hs hmin hg.1 hg.2
    (fun x hx ho=>min'_le T x (mem_filter.mpr ⟨hx,ho⟩)) hg2

/-- An odd number of layers directly gives an odd vertical projection. -/
theorem oddProjectionOddHeightStack (P:Finset (ℝ×ℝ)) (K:Finset ℝ)
    (hp:P.Nonempty) (hk:Odd K.card) :
    let S:=(P.product K).image (fun z=> (!₂[z.1.1,z.1.2,z.2] : P3))
    ∃ u:P3,u≠0 ∧ Odd (S.image (fun p=>inner ℝ p u)).card := by
  classical
  let u:P3:=!₂[0,0,1]
  have hu:u≠0:=by intro H;have H':=congrArg (fun v:P3=>v 2) H;norm_num [u] at H'
  have hi (z:(ℝ×ℝ)×ℝ):inner ℝ (!₂[z.1.1,z.1.2,z.2]:P3) u=z.2:=by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [u,dotProduct,Fin.sum_univ_three]
  refine ⟨u,hu,?_⟩
  rw [image_image]
  have H:(fun z:(ℝ×ℝ)×ℝ=>inner ℝ (!₂[z.1.1,z.1.2,z.2]:P3) u)=Prod.snd:=funext hi
  simp only [Function.comp_def,H]
  have h_eq:(P.product K).image Prod.snd=K:=by
    ext x;constructor
    · intro hx;obtain ⟨z,hz,rfl⟩:=mem_image.mp hx;exact (mem_product.mp hz).2
    · intro hx;obtain ⟨p,hp'⟩:=hp;exact mem_image.mpr ⟨(p,x),mem_product.mpr ⟨hp',hx⟩,rfl⟩
  rw [h_eq];exact hk

#print axioms oddProjectionSomeNearGapStack
#print axioms oddProjectionOddHeightStack
end
end OddProjectionResearch
