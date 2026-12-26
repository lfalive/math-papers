import Mathlib
namespace OddProjectionResearch
open scoped RealInnerProductSpace
open Finset
noncomputable section
abbrev P3 := EuclideanSpace ℝ (Fin 3)

/-- A nonzero direction orthogonal to any two prescribed vectors in 3D. -/
theorem commonOrthogonal3 (a b : P3) : ∃ u : P3,u≠0 ∧ inner ℝ a u=0 ∧ inner ℝ b u=0 := by
  classical
  let s : Finset P3 := {a,b}
  let W := Submodule.span ℝ (s : Set P3)
  have hW : Module.finrank ℝ W≤2 := by
    have h := finrank_span_finset_le_card (R:=ℝ) s
    have h2 : s.card≤2 := by dsimp [s];exact (card_insert_le _ _).trans (by simp)
    exact h.trans h2
  have hsum := W.finrank_add_finrank_orthogonal
  have hd : Module.finrank ℝ P3=3 := by simp [P3]
  have hne : Wᗮ ≠ ⊥ := by
    intro H
    rw [H,finrank_bot,hd] at hsum
    omega
  obtain ⟨u,hu,hun⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hne
  have ha : a∈W := Submodule.subset_span (by simp [s])
  have hb : b∈W := Submodule.subset_span (by simp [s])
  exact ⟨u,hun,W.inner_right_of_mem_orthogonal ha hu,W.inner_right_of_mem_orthogonal hb hu⟩

/-- A finite set of reals symmetric about zero and containing zero has
odd cardinality, without multiplicity assumptions. -/
theorem oddSymmetricLevels (L : Finset ℝ) (hz : 0∈L)
    (hs : ∀ x∈L,-x∈L) : Odd L.card := by
  classical
  let A:=L.filter (fun x=>0<x)
  let B:=L.filter (fun x=>x<0)
  let neg : ℝ ↪ ℝ := ⟨fun x=>-x,fun x y h=>by linarith⟩
  have he : B=A.map neg := by
    ext x
    constructor
    · intro hx
      have h:=mem_filter.mp hx
      exact mem_map.mpr ⟨-x,mem_filter.mpr ⟨hs x h.1,by linarith [h.2]⟩,by change -(-x)=x; simp⟩
    · rintro hx
      obtain ⟨y,hy,rfl⟩:=mem_map.mp hx
      have h:=mem_filter.mp hy
      exact mem_filter.mpr ⟨hs y h.1,by change -y<0;linarith [h.2]⟩
  have hc : B.card=A.card := by rw [he,card_map]
  have hdis : Disjoint A B := Finset.disjoint_left.mpr (fun x hx hy=>by
    have h1:0<x:=(mem_filter.mp hx).2
    have h2:x<0:=(mem_filter.mp hy).2
    linarith)
  have hzero : (0:ℝ)∉A∪B := by simp [A,B]
  have hL : L=insert 0 (A∪B) := by
    ext x
    constructor
    · intro hx
      rcases lt_trichotomy x 0 with h|rfl|h
      · exact mem_insert_of_mem (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hx,h⟩)))
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hx,h⟩)))
    · intro hx
      rcases mem_insert.mp hx with rfl|h
      · exact hz
      · rcases mem_union.mp h with h|h <;> exact (mem_filter.mp h).1
  rw [hL,card_insert_of_notMem hzero,card_union_of_disjoint hdis,hc]
  exact ⟨A.card,by omega⟩

/-- If a finite symmetric configuration is displaced pointwise by arbitrary
amounts along one fixed direction, the resulting set has an odd projection.
The map need not be injective. In particular one point can be moved arbitrarily. -/
theorem oddProjectionParallelDisplacements (P : Finset P3) (hp : P.Nonempty)
    (c d : P3) (hs : ∀ x∈P, c-(x-c)∈P)
    (f : P3→P3) (hf : ∀ x∈P,∃ t : ℝ,f x=x+t • d) :
    ∃ u : P3,u≠0 ∧ Odd (((P.image f).image (fun x=>inner ℝ x u)).card) := by
  classical
  obtain ⟨a,ha⟩:=hp
  obtain ⟨u,hu,hd,hau⟩:=commonOrthogonal3 d (a-c)
  let L := P.image (fun x=>inner ℝ (x-c) u)
  have hzero : 0∈L := mem_image.mpr ⟨a,ha,hau⟩
  have hsym : ∀ x∈L,-x∈L := by
    intro x hx
    obtain ⟨p,hp',rfl⟩:=mem_image.mp hx
    refine mem_image.mpr ⟨c-(p-c),hs p hp',?_⟩
    rw [show c-(p-c)-c= -(p-c) by abel,inner_neg_left]
  have hodd:=oddSymmetricLevels L hzero hsym
  let shift : ℝ ↪ ℝ := ⟨fun x=>x+inner ℝ c u,fun x y h=>add_right_cancel h⟩
  have he : ((P.image f).image (fun x=>inner ℝ x u))=L.map shift := by
    ext x
    rw [image_image]
    constructor
    · intro hx
      obtain ⟨p,hp',rfl⟩:=mem_image.mp hx
      obtain ⟨t,ht⟩:=hf p hp'
      refine mem_map.mpr ⟨inner ℝ (p-c) u,mem_image.mpr ⟨p,hp',rfl⟩,?_⟩
      change inner ℝ (p-c) u+inner ℝ c u=inner ℝ (f p) u
      rw [ht,inner_add_left,inner_smul_left,hd,inner_sub_left]
      simp
    · intro hx
      obtain ⟨y,hy,rfl⟩:=mem_map.mp hx
      obtain ⟨p,hp',rfl⟩:=mem_image.mp hy
      refine mem_image.mpr ⟨p,hp',?_⟩
      obtain ⟨t,ht⟩:=hf p hp'
      change inner ℝ (f p) u=inner ℝ (p-c) u+inner ℝ c u
      rw [ht,inner_add_left,inner_smul_left,hd,inner_sub_left]
      simp
  refine ⟨u,hu,?_⟩
  rwa [he,card_map]

/-- Exact set/ncard formulation of the parallel-displacement result. -/
theorem oddProjectionParallelDisplacementsSet (P : Set P3) (hp : P.Finite) (hne : P.Nonempty)
    (c d : P3) (hs : ∀ x∈P,c-(x-c)∈P)
    (f : P3→P3) (hf : ∀ x∈P,∃ t : ℝ,f x=x+t • d) :
    ∃ u : P3,u≠0 ∧ Odd ((Set.image (fun p=>inner ℝ p u) (f '' P)).ncard) := by
  classical
  obtain ⟨u,hu,ho⟩:=oddProjectionParallelDisplacements hp.toFinset (by simpa using hne) c d
    (by simpa using hs) f (by simpa using hf)
  refine ⟨u,hu,?_⟩
  have he : ((hp.toFinset.image f).image (fun p=>inner ℝ p u) : Set ℝ)=
      Set.image (fun p=>inner ℝ p u) (f '' P) := by simp
  rw [←he,Set.ncard_coe_finset]
  exact ho

/-- Replacing a single point of a finite symmetric configuration by any
point in 3D is insufficient to make an all-even configuration. This
contrasts with the corresponding planar one-moved-point construction. -/
theorem oddProjectionOneMovedPoint (P : Set P3) (hp : P.Finite) (c a b : P3)
    (ha : a∈P) (hs : ∀ x∈P,c-(x-c)∈P) :
    ∃ u : P3,u≠0 ∧ Odd ((Set.image (fun p=>inner ℝ p u) (insert b (P\{a}))).ncard) := by
  classical
  let f (x : P3) := if x=a then b else x
  have hf (x : P3) (_ : x∈P) : ∃ t : ℝ,f x=x+t • (b-a) := by
    by_cases hx : x=a
    · subst x
      exact ⟨1,by simp [f]⟩
    · exact ⟨0,by simp [f,hx]⟩
  have he : f '' P=insert b (P\{a}) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      by_cases h : y=a
      · simp [f,h]
      · rw [show f y=y by simp [f,h]]
        exact Set.mem_insert_iff.mpr (Or.inr ⟨hy,by simpa using h⟩)
    · intro hx
      rcases Set.mem_insert_iff.mp hx with rfl|hx
      · exact ⟨a,ha,by simp [f]⟩
      · refine ⟨x,hx.1,?_⟩
        have h : x≠a := hx.2
        simp [f,h]
  obtain ⟨u,hu,h⟩:=oddProjectionParallelDisplacementsSet P hp ⟨a,ha⟩ c (b-a) hs f hf
  exact ⟨u,hu,by rwa [←he]⟩

#print axioms oddProjectionOneMovedPoint
#print axioms commonOrthogonal3
#print axioms oddSymmetricLevels
#print axioms oddProjectionParallelDisplacementsSet
end
end OddProjectionResearch
