import XorDiameter

namespace XorOrbit
open Finset
variable {A : Finset ℕ} {b r s x y z t u v w l : ℕ}

def Inside (a c d : ℕ) := d = 0 ∨ d = a ∨ d = c ∨ d = a ^^^ c

/-- On each affine square only the empty set, the whole square,
    and one horizontal or vertical line are allowed. -/
structure Grid (A : Finset ℕ) (r s : ℕ) : Prop where
  cover : ∀ p ∈ A, p ^^^ r ∈ A ∨ p ^^^ s ∈ A
  along : ∀ p ∈ A, p ^^^ r ∈ A → (p ^^^ s ∈ A ↔ p ^^^ r ^^^ s ∈ A)

def Obstructs (A : Finset ℕ) := ∃ r s, r ≠ 0 ∧ s ≠ 0 ∧ r ≠ s ∧
  Grid A r s ∧ (core A r s).Nonempty

theorem turn (h : Grid A r s) : Grid A s r := by
  refine ⟨fun p hp => (h.cover p hp).symm,?_⟩
  intro p hp hs
  rw [show p ^^^ s ^^^ r = p ^^^ r ^^^ s by ac_rfl]
  constructor
  · exact fun hr => (h.along _ hp hr).mp hs
  intro he
  have hm : p ^^^ r ^^^ s ^^^ r ∈ A := by
    rw [show p ^^^ r ^^^ s ^^^ r = p ^^^ s ^^^ r ^^^ r by ac_rfl,cancel]
    exact hs
  have hu := (h.along _ he hm).mpr (by
    rw [show p ^^^ r ^^^ s ^^^ r ^^^ s = p ^^^ r ^^^ r ^^^ s ^^^ s by ac_rfl,cancel,cancel]
    exact hp)
  rwa [cancel] at hu

theorem grid_of_stuck (hr : Stuck A r s x) (hs : Stuck A s r z)
    (hx : x ∈ A) (hy : x ^^^ r ∈ A) (hz : z ∈ A) (ht : z ^^^ s ∈ A) :
    Grid A r s ∧ (core A r s).Nonempty := by
  by_cases hp : Period A r
  · exact ⟨⟨fun _ hu => Or.inl (hp _ hu),hr.along⟩,z,mem_filter.mpr ⟨hz,hp _ hz,ht⟩⟩
  have hxs := covered hr hs hx hy hp
  refine ⟨⟨?_,hr.along⟩,x,mem_filter.mpr ⟨hx,hy,hxs⟩⟩
  intro p hp
  exact or_iff_not_imp_left.mpr fun hn => (hr.holes _ hp hn).mpr hxs

theorem necessary_grid (hb : Fits A b) (hn : ¬ PairwiseOn A (Three A b)) :
    Obstructs A := by
  unfold PairwiseOn at hn
  push Not at hn
  obtain ⟨x,hx,y,hy,z,hz,t,ht,hxy,hzt,h⟩ := hn
  have h' : ¬ Three A b (z,t) (x,y) := fun hh => h (three_flip hh hx hy)
  refine ⟨x ^^^ y,z ^^^ t,neqmask hxy,neqmask hzt,?_,grid_of_stuck
    (stuck hb hx hy hz ht h) (stuck hb hz ht hx hy h') hx (by rwa [start]) hz (by rwa [start])⟩
  exact fun he => h ⟨_,same_mask hb hx hz ht he,_,idle _ _ _,idle _ _ _⟩

theorem hline (g : Grid A r s) (ha : x ∈ holes A r) :
    x ^^^ s ∈ holes A r := by
  obtain ⟨hx,hn⟩ := mem_filter.mp ha
  have hh := (g.cover _ hx).resolve_left hn
  exact mem_filter.mpr ⟨hh,fun he => hn (((turn g).along _ hx hh).mpr he)⟩

theorem hdisjoint (g : Grid A r s) (ha : x ∈ holes A r) (hb : x ∈ holes A s) : False :=
  (mem_filter.mp hb).2 ((g.cover x (mem_filter.mp ha).1).resolve_left (mem_filter.mp ha).2)

theorem no_offset (g : Grid A r s) (ha : x ∈ holes A r) (hb : y ∈ holes A s)
    (h : Inside r s (x ^^^ y)) : False := by
  have hy : y = x ^^^ (x ^^^ y) := (start x y).symm
  rcases h with h|h|h|h <;> rw [h] at hy
  · rw [Nat.xor_zero] at hy
    exact hdisjoint g ha (hy ▸ hb)
  · exact (mem_filter.mp ha).2 (hy ▸ (mem_filter.mp hb).1)
  · exact hdisjoint g (hline g ha) (hy ▸ hb)
  rw [Nat.xor_comm r s,← Nat.xor_assoc] at hy
  exact (mem_filter.mp (hline g ha)).2 (hy ▸ (mem_filter.mp hb).1)

theorem sides_ne (g : Grid A r s) (ha : x ∈ core A r s) (hb : y ∈ core A s r)
    (hxy : x ≠ y) (hu : u = x ∨ u ∈ holes A r) (hw : w = y ∨ w ∈ holes A s) : u ≠ w := by
  intro eq
  subst w
  rcases hu with h|h <;> rcases hw with k|k
  · exact hxy (h.symm.trans k)
  · exact (mem_filter.mp k).2 (h.symm ▸ (mem_filter.mp ha).2.2)
  · exact (mem_filter.mp h).2 (k.symm ▸ (mem_filter.mp hb).2.2)
  exact hdisjoint g h k

theorem transport (he : edge A b (u,v) (w,l)) (hne : u ≠ w) (hne' : v ≠ l) :
    u ^^^ v = w ^^^ l := by
  obtain ⟨d,_,hp⟩ := he
  simp only [Prod.mk.injEq,XorMoves.f] at hp
  obtain ⟨hw,hl⟩ := hp
  split at hw
  · split at hl
    · rw [hw,hl,show u ^^^ d ^^^ (v ^^^ d) = u ^^^ v ^^^ d ^^^ d by ac_rfl,cancel]
    exact (hne' hl.symm).elim
  exact (hne hw.symm).elim

#print axioms turn
#print axioms grid_of_stuck
#print axioms necessary_grid
#print axioms no_offset
#print axioms transport

end XorOrbit
