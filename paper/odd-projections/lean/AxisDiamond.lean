import AxisDifferences
namespace OddProjectionResearch
open Finset
noncomputable section

structure UnitBox (P : Finset Plane) : Prop where
  box : ∀ p ∈ P, -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1
  east : ∃ p ∈ P, p.1 = 1
  west : ∃ p ∈ P, p.1 = -1
  north : ∃ p ∈ P, p.2 = 1
  south : ∃ p ∈ P, p.2 = -1

structure Diamond (P : Finset Plane) : Prop where
  sums : ∀ p ∈ P, -1 ≤ p.1+p.2 ∧ p.1+p.2 ≤ 1
  diffs : ∀ p ∈ P, -1 ≤ p.1-p.2 ∧ p.1-p.2 ≤ 1
  east : (1,0) ∈ P
  west : (-1,0) ∈ P
  north : (0,1) ∈ P
  south : (0,-1) ∈ P

/-- A pair maximizing diagonal separation can be selected so its exact
vector occurs only once. Thus the separation is bounded by an axial width. -/
theorem axis_width_bound {P : Finset Plane} (H : UnitBox P) (he : AxisEven P)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (p : Plane) (hp : p ∈ P) (q : Plane) (hq : q ∈ P) :
    (p.1+s*p.2) - (q.1+s*q.2) ≤ 2 := by
  classical
  let f (x : Plane) := x.1+s*x.2
  obtain ⟨l,hl,hm⟩ := exists_min_image P f ⟨p,hp⟩
  obtain ⟨r,hr,hn⟩ := exists_max_image P f ⟨p,hp⟩
  let L := P.filter fun x => f x = f l
  let R := P.filter fun x => f x = f r
  obtain ⟨a,ha,ha'⟩ := exists_min_image L Prod.fst ⟨l,mem_filter.mpr ⟨hl,rfl⟩⟩
  obtain ⟨b,hb,hb'⟩ := exists_max_image R Prod.fst ⟨r,mem_filter.mpr ⟨hr,rfl⟩⟩
  have a0 := mem_filter.mp ha
  have b0 := mem_filter.mp hb
  have huniq : steps P (b.1-a.1) (b.2-a.2) = {(a,b)} := by
    ext ⟨x,y⟩
    constructor
    · intro hz
      obtain ⟨hxy,h1,h2⟩ := mem_filter.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      change y.1-x.1=b.1-a.1 at h1
      change y.2-x.2=b.2-a.2 at h2
      have hg : f y - f x = f b - f a := by
        dsimp only [f]
        linear_combination h1 + s*h2
      have hx' : f x = f l := by linarith only [hg,a0.2,b0.2,hm x hx,hn y hy]
      have hy' : f y = f r := by linarith only [hg,hx',a0.2,b0.2]
      have hl' := ha' x (mem_filter.mpr ⟨hx,hx'⟩)
      have hr' := hb' y (mem_filter.mpr ⟨hy,hy'⟩)
      have ex : f x = f a := hx'.trans a0.2.symm
      dsimp only [f] at ex
      apply mem_singleton.mpr
      rcases hs with rfl|rfl <;>
        exact Prod.ext (Prod.ext (by linarith only [hl',hr',h1])
          (by linarith only [hl',hr',h1,ex])) (Prod.ext (by linarith only [hl',hr',h1])
          (by linarith only [hl',hr',h1,h2,ex]))
    · intro h
      have e : (x,y) = (a,b) := mem_singleton.mp h
      cases e
      exact mem_filter.mpr ⟨mem_product.mpr ⟨a0.1,b0.1⟩,rfl,rfl⟩
  have hor : b.1-a.1=0 ∨ b.2-a.2=0 := by
    by_contra! Hn
    have h := he _ _ Hn.1 Hn.2
    rw [huniq,card_singleton] at h
    exact (by decide : ¬ Even (1:ℕ)) h
  have hbound : f b - f a ≤ 2 := by
    obtain ⟨i,j,k,m⟩ := H.box a a0.1
    obtain ⟨n,o,r',t⟩ := H.box b b0.1
    dsimp only [f]
    rcases hor with e|e <;> rcases hs with rfl|rfl <;> linarith only [i,j,k,m,n,o,r',t,e]
  change f p - f q ≤ 2
  linarith only [hn p hp,hm q hq,a0.2,b0.2,hbound]

theorem axis_diamond {P : Finset Plane} (H : UnitBox P) (he : AxisEven P) :
    Diamond P := by
  obtain ⟨e,he',e1⟩ := H.east
  obtain ⟨w,hw,w1⟩ := H.west
  obtain ⟨n,hn,n2⟩ := H.north
  obtain ⟨s,hs,s2⟩ := H.south
  have h (p : Plane) (hp : p ∈ P) (q : Plane) (hq : q ∈ P) :
      p.1+p.2-(q.1+q.2) ≤ 2 ∧ p.1-p.2-(q.1-q.2) ≤ 2 := by
    constructor
    · simpa only [one_mul] using axis_width_bound H he 1 (Or.inl rfl) p hp q hq
    · simpa only [neg_one_mul,sub_eq_add_neg] using
        axis_width_bound H he (-1) (Or.inr rfl) p hp q hq
  have x := h e he' w hw
  have y := h n hn s hs
  have a := h e he' s hs
  have b := h n hn w hw
  have c := h e he' n hn
  have d := h s hs w hw
  have e2 : e.2 = 0 := by linarith
  have w2 : w.2 = 0 := by linarith
  have n1 : n.1 = 0 := by linarith
  have s1 : s.1 = 0 := by linarith
  refine ⟨?_,?_,(show e = (1,0) from Prod.ext e1 e2) ▸ he',
    (show w = (-1,0) from Prod.ext w1 w2) ▸ hw,
    (show n = (0,1) from Prod.ext n1 n2) ▸ hn,
    (show s = (0,-1) from Prod.ext s1 s2) ▸ hs⟩
  · intro p hp
    constructor <;> linarith only [e1,e2,w1,w2,(h e he' p hp).1,(h p hp w hw).1]
  · intro p hp
    constructor <;> linarith only [e1,e2,w1,w2,(h e he' p hp).2,(h p hp w hw).2]

#print axioms axis_width_bound
#print axioms axis_diamond
end
end OddProjectionResearch
