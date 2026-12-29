import XorGrid
namespace XorOrbit
open Finset
variable {A : Finset ℕ} {b r s x y z t u v w l : ℕ}

def Spoke (A : Finset ℕ) (r x y u v : ℕ) :=
  (u = x ∧ v ∈ holes A r) ∨ (v = y ∧ u ∈ holes A r)

theorem vertices (hx : x ∈ A) (hy : y ∈ A) (he : edge A b (x,y) (u,v)) : u ∈ A ∧ v ∈ A := by
  obtain ⟨d,_,e⟩ := he
  exact ⟨(Prod.mk.inj e).1.symm ▸ stay d hx, (Prod.mk.inj e).2.symm ▸ stay d hy⟩

theorem neighborhood (hx : x ∈ A) (hy : y ∈ A) (hr : x ^^^ y = r)
    (h : edge A b (x,y) (u,v)) : u ^^^ v = r ∨ Spoke A r x y u v := by
  obtain ⟨hu,hv⟩ := vertices hx hy h
  subst r
  rcases move_shapes h with hs|⟨he,hn⟩|⟨he,hn⟩
  · exact Or.inl hs
  · exact Or.inr (Or.inl ⟨he,mem_filter.mpr ⟨hv,hn⟩⟩)
  exact Or.inr (Or.inr ⟨he,mem_filter.mpr ⟨hu,hn⟩⟩)

theorem alive (g : Grid A r s) (hu : u ∈ A) (hv : v ∈ A) (he : u ^^^ v = r) :
    u ^^^ s ∈ A ↔ v ^^^ s ∈ A := by
  have ev : u ^^^ r = v := by rw [←he,start]
  have a := g.along u hu (ev.symm ▸ hv)
  rwa [ev] at a

theorem aligned (g : Grid A r s) (hne : r ≠ s) (hu : u ∈ A) (hv : v ∈ A)
    (hw : w ∈ A) (hl : l ∈ A) (he : edge A b (u,v) (w,l)) (hr : u ^^^ v = r)
    (hs : w ^^^ l = s) : False := by
  rcases neighborhood hu hv hr he with e|⟨ha,h⟩|⟨ha,h⟩
  · exact hne (e.symm.trans hs)
  · apply (mem_filter.mp h).2
    exact (alive (turn g) hw hl hs).mp (by rw [ha,←hr,start]; exact hv)
  apply (mem_filter.mp h).2
  exact (alive (turn g) hw hl hs).mpr (by rw [ha,←hr,Nat.xor_comm u v,start];exact hu)

theorem spoke_flags (g : Grid A r s) (hz : z ∈ core A s r) (ht : t ∈ core A s r)
    (sp : Spoke A s z t w l) : w ^^^ r ∈ A ∧ l ^^^ r ∈ A ∧ ¬(w ^^^ s ∈ A ↔ l ^^^ s ∈ A) := by
  have active {x} (h : x ∈ holes A s) :=
    (g.cover x (mem_filter.mp h).1).resolve_right (mem_filter.mp h).2
  rcases sp with ⟨e,h⟩|⟨e,h⟩
  · subst w
    exact ⟨(mem_filter.mp hz).2.2,active h,
      fun he => (mem_filter.mp h).2 (he.mp (mem_filter.mp hz).2.1)⟩
  subst l
  exact ⟨active h,(mem_filter.mp ht).2.2,
    fun he => (mem_filter.mp h).2 (he.mpr (mem_filter.mp ht).2.1)⟩

theorem edge_spoke (g : Grid A r s) (hz : z ∈ core A s r) (ht : t ∈ core A s r)
    (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A) (hl : l ∈ A) (hr : u ^^^ v = r)
    (he : edge A b (u,v) (w,l)) (sp : Spoke A s z t w l) : False := by
  obtain ⟨h₁,h₂,hn⟩ := spoke_flags g hz ht sp
  rcases neighborhood hu hv hr he with h|⟨_,hh⟩|⟨_,hh⟩
  · exact hn (alive g hw hl h)
  · exact (mem_filter.mp hh).2 h₂
  exact (mem_filter.mp hh).2 h₁

theorem locate (sp : Spoke A r x y u v) :
    (u = x ∨ u ∈ holes A r) ∧ (v = y ∨ v ∈ holes A r) ∧
    ∃ e ∈ ({x,y} : Finset ℕ), ∃ h ∈ holes A r, u ^^^ v = e ^^^ h := by
  rcases sp with ⟨e,h⟩|⟨e,h⟩
  · exact ⟨Or.inl e,Or.inr h,x,by simp,v,h,by rw [e]⟩
  exact ⟨Or.inr h,Or.inl e,y,by simp,u,h,by rw [e,Nat.xor_comm]⟩

theorem spoke_spoke (g : Grid A r s) (hx : x ∈ core A r s) (hy : y ∈ core A r s)
    (hz : z ∈ core A s r) (ht : t ∈ core A s r) (h₁ : x ≠ z) (h₂ : y ≠ t)
    (near : ∀ a ∈ ({x,y} : Finset ℕ), ∀ c ∈ ({z,t} : Finset ℕ), Inside r s (a ^^^ c))
    (sp : Spoke A r x y u v) (sq : Spoke A s z t w l) (he : edge A b (u,v) (w,l)) : False := by
  obtain ⟨a,b,i,hi,p,hp,hp'⟩ := locate sp
  obtain ⟨c,d,j,hj,q,hq,hq'⟩ := locate sq
  have h := transport he (sides_ne g hx hz h₁ a c) (sides_ne g hy ht h₂ b d)
  rw [hp',hq'] at h
  have eq : p ^^^ q = i ^^^ j := by
    rw [← start i p,h]
    rw [show i ^^^ (j ^^^ q) ^^^ q = i ^^^ j ^^^ q ^^^ q by ac_rfl,cancel]
  exact no_offset g hp hq (by rw [eq];exact near _ hi _ hj)

theorem blocks (g : Grid A r s) (hne : r ≠ s)
    (hx : x ∈ core A r s) (hy : y ∈ core A r s)
    (hz : z ∈ core A s r) (ht : t ∈ core A s r)
    (hr : x ^^^ y = r) (hs : z ^^^ t = s) (h₁ : x ≠ z) (h₂ : y ≠ t)
    (near : ∀ a ∈ ({x,y} : Finset ℕ), ∀ c ∈ ({z,t} : Finset ℕ), Inside r s (a ^^^ c)) :
    ¬Three A b (x,y) (z,t) := by
  rintro ⟨⟨u,v⟩,h,⟨w,l⟩,k,he⟩
  have hx' := (mem_filter.mp hx).1
  have hy' := (mem_filter.mp hy).1
  have hz' := (mem_filter.mp hz).1
  have ht' := (mem_filter.mp ht).1
  obtain ⟨hu,hv⟩ := vertices hx' hy' h
  obtain ⟨hw,hl⟩ := vertices hz' ht' k
  have hb := back he hw hl
  rcases neighborhood hx' hy' hr h with e|e <;>
    rcases neighborhood hz' ht' hs k with f|f
  · exact aligned g hne hu hv hw hl hb e f
  · exact edge_spoke g hz ht hu hv hw hl e hb f
  · exact edge_spoke (turn g) hx hy hw hl hu hv f he e
  exact spoke_spoke g hx hy hz ht h₁ h₂ near e f hb

theorem next_core (g : Grid A r s) (h : x ∈ core A r s) :
    x ^^^ r ∈ core A s r := by
  obtain ⟨hx,hr,hs⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hr,(g.along _ hx hr).mp hs,by rw [cancel];exact hx⟩

theorem core_swap (h : x ∈ core A r s) : x ∈ core A s r :=
  mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.symm⟩

theorem grid_blocks {b : ℕ} (o : Obstructs A) : ¬PairwiseOn A (Three A b) := by
  obtain ⟨r,s,hr,hs,hne,g,x,hx⟩ := o
  let y := x ^^^ r
  let t := y ^^^ s
  have hy : y ∈ core A s r := next_core g hx
  have ht : t ∈ core A s r := core_swap (next_core (turn g) hy)
  have h₁ : x ≠ y := fun e => hr (by rw [← start x r,show x ^^^ r = x from e.symm,Nat.xor_self])
  have h₂ : y ≠ t := fun e => hs (by rw [← start y s,show y ^^^ s = y from e.symm,Nat.xor_self])
  have eq : x ^^^ y = r := start _ _
  have eq' : y ^^^ t = s := start _ _
  intro h
  have ha := (mem_filter.mp hy).1
  apply blocks g hne hx (core_swap hy) hy ht eq eq' h₁ h₂ _ (h x (mem_filter.mp hx).1 _ ha _ ha _
    (mem_filter.mp ht).1 h₁ h₂)
  intro a ha c hc
  simp only [mem_insert,mem_singleton] at ha hc
  have h₃ : x ^^^ t = r ^^^ s := by
    unfold t
    rw [← Nat.xor_assoc,eq]
  rcases ha with h|h <;> rcases hc with e|e <;> rw [h,e] <;> simp [Inside,eq,eq',h₃]

theorem diameter_three_iff (hb : Fits A b) :
    PairwiseOn A (Three A b) ↔ ¬Obstructs A :=
  ⟨fun h o => grid_blocks o h, fun hn => Classical.byContradiction fun h => hn (necessary_grid hb h)⟩

#print axioms aligned
#print axioms edge_spoke
#print axioms spoke_spoke
#print axioms blocks
#print axioms grid_blocks
#print axioms diameter_three_iff

end XorOrbit
