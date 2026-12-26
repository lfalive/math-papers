import Spatial
namespace StackPencil
open Finset Module
open scoped Classical RealInnerProductSpace
noncomputable section
variable {F : Type*} [Field F] [Algebra F ℝ]
set_option maxHeartbeats 1800000

variable {K : Finset ℝ} {k l s t : ℝ}

def Ordinary (F : Type*) [Field F] [Algebra F ℝ] (K : Finset ℝ) (k l s : ℝ) :=
  ∀ u ∈ K, u ≠ l → ∃ c : F, u=k+s*algebraMap F ℝ c

theorem exception_gap (hne : k ≠ l) (he : s*t=l-k) (ho : Ordinary F K k l s) :
    Gap F t K k l := by
  refine ⟨hne,?_⟩
  intro u hu v hv huv hf hg
  by_cases h : u=l
  · subst u
    obtain ⟨c,hc⟩ := ho v hv huv.symm
    have hn : c ≠ 0 := by
      intro hh
      rw [hh,map_zero,mul_zero,add_zero] at hc
      exact (hf.resolve_left (not_not.mpr rfl)) hc
    refine ⟨-c,1,neg_ne_zero.mpr hn,?_⟩
    rw [map_neg,map_one,hc]
    linear_combination -(algebraMap F ℝ c)*he
  by_cases g : v=l
  · subst v
    obtain ⟨c,hc⟩ := ho u hu huv
    have hn : c ≠ 0 := by
      intro hh
      rw [hh,map_zero,mul_zero,add_zero] at hc
      exact (hg.resolve_left (not_not.mpr rfl)) hc
    refine ⟨c,-1,hn,?_⟩
    rw [map_neg,map_one,hc]
    linear_combination (algebraMap F ℝ c)*he
  obtain ⟨c,hc⟩ := ho u hu h
  obtain ⟨d,hd⟩ := ho v hv g
  refine ⟨c-d,0,sub_ne_zero.mpr (fun eq => huv (by rw [hc,hd,eq])),?_⟩
  rw [map_zero,map_sub,hc,hd]
  linear_combination (algebraMap F ℝ c-algebraMap F ℝ d)*he

theorem exception_isolated (hk : k ∈ K) (hl : l ∈ K) (hne : k ≠ l) (he : s*t=l-k)
    (ho : Ordinary F K k l s) : Isolated F t K :=
  ⟨k,hk,l,hl,exception_gap hne he ho⟩

theorem one_transcendental_layer (P : Finset Point) (hp : P.Nonempty)
    (hk : k ∈ K) (hl : l ∈ K) (hne : k ≠ l) (he : s*t=l-k) (ho : Ordinary F K k l s)
    (ht : Transcendental F t) : OddSpatial (prism P K) :=
  transcendental_stack P K hp (exception_isolated hk hl hne he ho) ht

theorem one_algebraic_layer (P : Finset Point) (hp : P.Nonempty)
    {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hk : k ∈ K) (hl : l ∈ K) (hne : k ≠ l) (he : s*t=l-k) (ho : Ordinary F K k l s)
    (ht : (P.image (coord a b)).card ≤ (minpoly F t).natDegree) :
    OddSpatial (prism P K) :=
  degree_stack P K hp hab (exception_isolated hk hl hne he ho) ht

theorem two_cover (S : Set Three) (hs : S.Finite) {a b : ℝ}
    (hab : a ≠ 0 ∨ b ≠ 0) (U : Finset Point) (hu : U=hs.toFinset.image (flatten a b))
    (h : Gap F t (U.image Prod.snd) k l)
    (hl : (row U l).Nonempty) (hk : (row U k).Nonempty)
    (hc : U.image Prod.fst = row U l ∪ row U k)
    (hi : Enough F t (U.image Prod.fst).card) : OddSpatial S := by
  obtain ⟨o,ho⟩ := hl
  have he := mem_union_left (row U k) ho
  apply spatial_rows S hs hab U hu h ⟨_,ho⟩ hk he _ hi
  · exact space_rank _ _ (hc.symm ▸ he)
  rw [hc]

#print axioms exception_gap
#print axioms one_transcendental_layer
#print axioms one_algebraic_layer
#print axioms two_cover
end
end StackPencil
