import StackAffine
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace
noncomputable section

private theorem normalize_coordinate (P : Finset Plane) (hp : P.Nonempty)
    (f : Plane → ℝ) :
    (∃ l, ∀ p ∈ P, f p = l) ∨
    ∃ A c : ℝ, 0 < A ∧ (∀ p ∈ P, -1 ≤ A*f p+c ∧ A*f p+c ≤ 1) ∧
      (∃ p ∈ P, A*f p+c=1) ∧ (∃ p ∈ P, A*f p+c= -1) := by
  obtain ⟨p,hp',hlo⟩ := exists_min_image P f hp
  obtain ⟨q,hq',hhi⟩ := exists_max_image P f hp
  rcases (hlo q hq').eq_or_lt with he|hlt
  · exact .inl ⟨f p,fun z hz => le_antisymm ((hhi z hz).trans_eq he.symm) (hlo z hz)⟩
  right
  let A := 2 / (f q - f p)
  have ha : 0 < A := div_pos (by norm_num) (sub_pos.mpr hlt)
  have hprod : A * (f q - f p) = 2 := div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'
  refine ⟨A,-1-A*f p,ha,?_,⟨q,hq',by linarith⟩,⟨p,hp',by ring⟩⟩
  intro z hz
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (hlo z hz) ha.le]
  · linarith only [hprod,mul_le_mul_of_nonneg_left (hhi z hz) ha.le]

theorem stack_odd_heights (P : Finset Plane) (K : Finset ℝ)
    (hp : P.Nonempty) (hk : Odd K.card) : StackOdd P K := by
  classical
  let u : P3 := !₂[0,0,1]
  refine ⟨u,?_,?_⟩
  · intro h
    have he := congrArg (fun w : P3 => w 2) h
    simp [u] at he
  rw [image_image]
  have heq : (fun p => inner ℝ p u) ∘ (fun z : StackPoint => (!₂[z.1.1,z.1.2,z.2] : P3)) =
      Prod.snd := by
    funext z
    simp [u,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]
  have hK : (P.product K).image Prod.snd = K := by
    ext k
    simp
    obtain ⟨⟨x,y⟩,h⟩ := hp
    exact fun _ => ⟨x,y,h⟩
  rw [heq,hK]
  exact hk

/-- No bound on the number, spacing or multiplicities of rich horizontal
and vertical lines. The heights can be any finite nonempty set. -/
theorem stack_axis_triples (P : Finset Plane) (K : Finset ℝ)
    (hp : P.Nonempty) (hk : K.Nonempty) (ht : AxisTriples P) :
    StackOdd P K := by
  classical
  by_cases hK : ¬2 ≤ K.card
  · have := card_pos.mpr hk
    apply stack_odd_heights P K hp
    rw [Nat.odd_iff]; omega
  have hK := not_not.mp hK
  rcases normalize_coordinate P hp Prod.fst with ⟨l,hl⟩|⟨A,c,ha,hx,he,hw⟩
  · exact stack_constant_base P K hp hk 1 0 l (.inl one_ne_zero)
      (fun p h => by simpa [rowMap] using hl p h)
  rcases normalize_coordinate P hp Prod.snd with ⟨l,hl⟩|⟨D,d,hd,hy,hn,hs⟩
  · exact stack_constant_base P K hp hk 0 1 l (.inr one_ne_zero)
      (fun p h => by simpa [rowMap] using hl p h)
  let g (p : Plane) := (A*p.1+c,D*p.2+d)
  have hb : UnitBox (P.image g) := by
    constructor
    · intro z hz
      obtain ⟨p,hp',rfl⟩ := mem_image.mp hz
      exact ⟨(hx p hp').1,(hx p hp').2,hy p hp'⟩
    · obtain ⟨p,h,e⟩ := he
      exact ⟨g p,mem_image_of_mem g h,e⟩
    · obtain ⟨p,h,e⟩ := hw
      exact ⟨g p,mem_image_of_mem g h,e⟩
    · obtain ⟨p,h,e⟩ := hn
      exact ⟨g p,mem_image_of_mem g h,e⟩
    · obtain ⟨p,h,e⟩ := hs
      exact ⟨g p,mem_image_of_mem g h,e⟩
  have ht' : AxisTriples (P.image g) := by
    intro a b t ha' hb'
    let M := P.filter fun p => a*A*p.1+b*D*p.2 = t-a*c-b*d
    have hsub : ((P.image g).filter fun p => a*p.1+b*p.2 = t) ⊆ M.image g := by
      intro z hz
      obtain ⟨h,hz'⟩ := mem_filter.mp hz
      obtain ⟨p,hp',rfl⟩ := mem_image.mp h
      refine mem_image.mpr ⟨p,mem_filter.mpr ⟨hp',?_⟩,rfl⟩
      dsimp [g] at hz'
      linarith only [hz']
    exact (card_le_card hsub).trans (card_image_le.trans
      (ht _ _ _ (mul_ne_zero ha' ha.ne') (mul_ne_zero hb' hd.ne')))
  apply stack_affine P K A 0 0 D c d (by simpa using mul_ne_zero ha.ne' hd.ne')
  simpa only [zero_mul,add_zero,zero_add,g] using stack_unit_box hb ht' K hK

#print axioms stack_odd_heights
#print axioms stack_axis_triples
end
end OddProjectionResearch
