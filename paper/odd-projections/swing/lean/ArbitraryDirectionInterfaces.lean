import FiniteOrderedLayerCount
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace
noncomputable section

/-- For arbitrary layers at strictly increasing heights, choose slope t
dominating all adjacent endpoint ratios. The oddness criterion is exactly
the parity difference between the total number of within-layer projected
levels and the number of tight adjacent interfaces. -/
theorem oddProjectionArbitraryDirectionInterfaces (P:ℕ→Finset (ℝ×ℝ)) (h L U:ℕ→ℝ)
    (n:ℕ) (t α β:ℝ) (hdir:α≠0 ∨ β≠0)
    (hL:∀ i,L i∈(P i).image (fun x : ℝ×ℝ=>α*x.1+β*x.2)) (hU:∀ i,U i∈(P i).image (fun x : ℝ×ℝ=>α*x.1+β*x.2))
    (hbound:∀ i,∀ x∈(P i).image (fun x : ℝ×ℝ=>α*x.1+β*x.2),L i≤x ∧ x≤U i)
    (hheight:∀ i<n,h i<h (i+1))
    (hmax:∀ i<n,(U i-L (i+1))/(h (i+1)-h i)≤t)
    (hpar:Odd ((∑ i∈range (n+1),((P i).image (fun x : ℝ×ℝ=>α*x.1+β*x.2)).card) +
      ((range n).filter (fun i=>(U i-L (i+1))/(h (i+1)-h i)=t)).card)) :
    ∃ u:P3,u≠0 ∧ Odd
      (((range (n+1)).biUnion (fun i=>(P i).image (fun x : ℝ×ℝ=>(!₂[x.1,x.2,h i]:P3)))).image
        (fun p=>inner ℝ p u)).card := by
  classical
  let A:=fun i=>(P i).image (fun x : ℝ×ℝ=>α*x.1+β*x.2)
  let S:=fun i=>(A i).image (fun x=>x+t*h i)
  let L':=fun i=>L i+t*h i
  let U':=fun i=>U i+t*h i
  have hL' (i:ℕ):L' i∈S i:=mem_image.mpr ⟨L i,hL i,rfl⟩
  have hU' (i:ℕ):U' i∈S i:=mem_image.mpr ⟨U i,hU i,rfl⟩
  have hbounds' (i:ℕ) (x:ℝ) (hx:x∈S i):L' i≤x ∧ x≤U' i:=by
    obtain ⟨y,hy,he⟩:=mem_image.mp hx
    obtain ⟨H1,H2⟩:=hbound i y hy
    change y+t*h i=x at he
    dsimp[L',U'];constructor <;> linarith
  have hord (i:ℕ) (hi:i<n):U' i≤L' (i+1):=by
    have H:0<h (i+1)-h i:=sub_pos.mpr (hheight i hi)
    have hh:U i-L (i+1)≤t*(h (i+1)-h i):=(div_le_iff₀ H).mp (hmax i hi)
    dsimp[U',L'];nlinarith only [hh]
  have hcount:=finite_ordered_layer_union_count S L' U' hL' hU' hbounds' n hord
  have hcard (i:ℕ):(S i).card=(A i).card:=card_image_of_injective _ (fun x y h=>add_right_cancel h)
  simp only [hcard] at hcount
  have hf : (range n).filter (fun i=>U' i=L' (i+1)) =
    (range n).filter (fun i=>(U i-L (i+1))/(h (i+1)-h i)=t) := by
    ext i
    simp only[mem_filter]
    constructor
    · rintro ⟨hi,he⟩
      have H:0<h (i+1)-h i:=sub_pos.mpr (hheight i (mem_range.mp hi))
      refine ⟨hi,(div_eq_iff (ne_of_gt H)).mpr ?_⟩
      dsimp[U',L'] at he
      nlinarith only [he]
    · rintro ⟨hi,he⟩
      have H:0<h (i+1)-h i:=sub_pos.mpr (hheight i (mem_range.mp hi))
      have hh:U i-L (i+1)=t*(h (i+1)-h i):=(div_eq_iff (ne_of_gt H)).mp he
      refine ⟨hi,?_⟩
      dsimp[U',L'];nlinarith only[hh]
  rw[hf] at hcount
  change Odd ((∑ i∈range (n+1),(A i).card)+_) at hpar
  have ho:Odd ((range (n+1)).biUnion S).card:=by
    obtain ⟨k,hk⟩:=hpar
    let c:=((range n).filter (fun i=>(U i-L (i+1))/(h (i+1)-h i)=t)).card
    change ((range (n+1)).biUnion S).card+c=_ at hcount
    change _+c=2*k+1 at hk
    exact ⟨k-c,by omega⟩
  let u:P3:=!₂[α,β,t]
  have hu:u≠0:=by
    intro he
    rcases hdir with H|H
    · have H0:=congrArg (fun v:P3=>v 0) he
      norm_num[u] at H0
      exact H H0
    · have H1:=congrArg (fun v:P3=>v 1) he
      norm_num[u] at H1
      exact H H1
  refine ⟨u,hu,?_⟩
  have hproj (i:ℕ) (x:ℝ×ℝ):inner ℝ (!₂[x.1,x.2,h i]:P3) u=α*x.1+β*x.2+t*h i:=by
    rw[EuclideanSpace.inner_eq_star_dotProduct]
    simp[u,dotProduct,Fin.sum_univ_three]
  have he : (((range (n+1)).biUnion (fun i=>(P i).image (fun x : ℝ×ℝ=>(!₂[x.1,x.2,h i]:P3)))).image
        (fun p=>inner ℝ p u))=(range (n+1)).biUnion S:=by
    ext z
    simp only [S,mem_image,mem_biUnion]
    constructor
    · rintro ⟨p,⟨i,hi,x,hx,rfl⟩,he⟩
      exact ⟨i,hi,α*x.1+β*x.2,mem_image.mpr ⟨x,hx,rfl⟩,by rw[←hproj];exact he⟩
    · rintro ⟨i,hi,y,hy,he⟩
      obtain ⟨x,hx,rfl⟩:=mem_image.mp hy
      exact ⟨!₂[x.1,x.2,h i],⟨i,hi,x,hx,rfl⟩,by rw[hproj];exact he⟩
  rwa[he]

#print axioms oddProjectionArbitraryDirectionInterfaces
end
end OddProjectionResearch
