import EightSeedStack
namespace OddProjectionResearch
open Finset
noncomputable section

/-- Every line with three or more points is horizontal or vertical. -/
def AxisTriples (P : Finset Plane) : Prop :=
  ∀ a b t : ℝ, a ≠ 0 → b ≠ 0 →
    (P.filter fun p => a*p.1+b*p.2 = t).card ≤ 2

def steps (P : Finset Plane) (u v : ℝ) :=
  (P.product P).filter fun z => z.2.1-z.1.1 = u ∧ z.2.2-z.1.2 = v

def AxisEven (P : Finset Plane) : Prop :=
  ∀ u v : ℝ, u ≠ 0 → v ≠ 0 → Even (steps P u v).card

private def adapt (u v : ℝ) (p : Plane) : Plane :=
  (u*p.1+0*p.2,v*p.1+(-u)*p.2)

private theorem adapt_inj (u v : ℝ) (hu : u ≠ 0) :
    Function.Injective (adapt u v) := by
  intro p q h
  have e := congrArg Prod.fst h
  have f := congrArg Prod.snd h
  simp only [adapt,zero_mul,add_zero] at e f
  have hx := mul_left_cancel₀ hu e
  rw [hx] at f
  exact Prod.ext hx (mul_left_cancel₀ (neg_ne_zero.mpr hu) (add_left_cancel f))

private theorem adapt_card (P : Finset Plane) (u v : ℝ) (hu : u ≠ 0) :
    (steps P u v).card =
      ((horizontalPairs (baseChange P u 0 v (-u))).filter
        fun z => displacement z = u*u).card := by
  classical
  let f := adapt u v
  have hf : Function.Injective f := adapt_inj u v hu
  apply card_bij (fun (z : Plane × Plane) _ => (f z.1,f z.2))
  · rintro ⟨p,q⟩ hz
    obtain ⟨hpq,h1,h2⟩ := mem_filter.mp hz
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    change q.1-p.1 = u at h1
    change q.2-p.2 = v at h2
    have hd : (f q).1-(f p).1 = u*u := by
      dsimp [f,adapt]
      linear_combination u*h1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_image.mpr ⟨p,hp,rfl⟩,mem_image.mpr ⟨q,hq,rfl⟩⟩,?_,?_⟩,hd⟩
    · change (f p).2 = (f q).2
      dsimp [f,adapt]
      linear_combination -v*h1 + u*h2
    · exact sub_pos.mp (hd.symm ▸ mul_self_pos.mpr hu)
  · intro x _ y _ h
    exact Prod.ext (hf (congrArg Prod.fst h)) (hf (congrArg Prod.snd h))
  · rintro ⟨x,y⟩ hz
    obtain ⟨hz,hd⟩ := mem_filter.mp hz
    obtain ⟨hm,he,_⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    obtain ⟨p,hp,hx⟩ := mem_image.mp hx
    obtain ⟨q,hq,hy⟩ := mem_image.mp hy
    change f p = x at hx
    change f q = y at hy
    subst x
    subst y
    have h1 : q.1 - p.1 = u := by
      apply mul_left_cancel₀ hu
      dsimp [displacement,f,adapt] at hd
      linarith only [hd]
    refine ⟨(p,q),mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,h1,?_⟩,rfl⟩
    change q.2 - p.2 = v
    apply mul_left_cancel₀ hu
    dsimp [f,adapt] at he
    linear_combination he + v*h1

/-- Along a direction without a collinear triple, an all-even stack
forces even multiplicity separately for every exact displacement vector. -/
theorem axis_even_of_no_stack (P : Finset Plane) (K : Finset ℝ)
    (hp : P.Nonempty) (hk : 2 ≤ K.card) (ht : AxisTriples P)
    (hno : ¬StackOdd P K) : AxisEven P := by
  classical
  intro u v hu hv
  by_contra h
  apply hno
  apply stack_of_sparse_rows P K hp hk u 0 v (-u)
  · rw [adapt_card P u v hu] at h
    exact ⟨u*u,Nat.not_even_iff_odd.mp h⟩
  · intro t
    let M := P.filter fun p => v*p.1 + (-u)*p.2 = t
    have hsub : ((baseChange P u 0 v (-u)).filter fun p => p.2 = t) ⊆
        M.image (adapt u v) := by
      intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,he⟩,rfl⟩
    exact (card_le_card hsub).trans (card_image_le.trans (ht v (-u) t hv (neg_ne_zero.mpr hu)))

#print axioms axis_even_of_no_stack
end
end OddProjectionResearch
