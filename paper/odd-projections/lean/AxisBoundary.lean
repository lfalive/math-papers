import AxisReflection
namespace OddProjectionResearch
open Finset
noncomputable section

def supported (P : Finset Plane) (z : Plane) : Prop := z ∈ P ∨ -z ∈ P

def mismatch (P : Finset Plane) (z : Plane) : Prop := defect P z ∨ defect P (-z)

theorem mismatch_neg {P : Finset Plane} {z : Plane} (h : mismatch P z) :
    mismatch P (-z) := by
  simpa only [mismatch,neg_neg,or_comm] using h

private theorem exclude_defect {P : Finset Plane} (ht : AxisTriples P) (he : AxisEven P)
    {a b : Plane} (ha : a ∈ P) (ha' : -a ∈ P) (hb : defect P b)
    (h1 : a.1 ≠ b.1) (h2 : a.2 ≠ b.2) (hu : a.1+b.1 ≠ 0) (hv : a.2+b.2 ≠ 0)
    (hun : ∀ u v : Plane, supported P u → mismatch P v →
      u.1+v.1 = a.1+b.1 → u.2+v.2 = a.2+b.2 → u = a ∧ v = b) : False := by
  apply defect_pair ht he ha ha' hb h1 h2 hu hv
  intro x hx y hy e1 e2 h
  rcases h with h|h
  · have H := hun y (-x) (.inl hy) (mismatch_neg (.inl h))
      (by simp only [Prod.fst_neg];linarith) (by simp only [Prod.snd_neg];linarith)
    exact False.elim (hb.2 (by rw [←H.2,neg_neg];exact hx))
  · have H := hun (-x) y (.inr (by simpa using hx)) (.inl h)
      (by simp only [Prod.fst_neg];linarith) (by simp only [Prod.snd_neg];linarith)
    exact ⟨by rw [←H.1,neg_neg],H.2⟩

theorem exclude_mismatch {P : Finset Plane} (ht : AxisTriples P) (he : AxisEven P)
    {a b : Plane} (ha : a ∈ P) (ha' : -a ∈ P) (hb : mismatch P b)
    (h1 : a.1 ≠ b.1) (h2 : a.2 ≠ b.2) (hu : a.1+b.1 ≠ 0) (hv : a.2+b.2 ≠ 0)
    (hun : ∀ u v : Plane, supported P u → mismatch P v →
      u.1+v.1 = a.1+b.1 → u.2+v.2 = a.2+b.2 → u = a ∧ v = b) : False := by
  rcases hb with hb|hb
  · exact exclude_defect ht he ha ha' hb h1 h2 hu hv hun
  apply exclude_defect ht he ha' (by simpa using ha) hb
    (by simpa using h1) (by simpa using h2)
    (by simp only [Prod.fst_neg];intro h;apply hu;linarith)
    (by simp only [Prod.snd_neg];intro h;apply hv;linarith)
  intro u v hu' hv' e1 e2
  simp only [Prod.fst_neg,Prod.snd_neg] at e1 e2
  have hn : supported P (-u) := by simpa only [supported,neg_neg,or_comm] using hu'
  have H := hun (-u) (-v) hn (mismatch_neg hv')
    (by simp only [Prod.fst_neg];linarith) (by simp only [Prod.snd_neg];linarith)
  rw [←H.1,←H.2,neg_neg,neg_neg]
  exact ⟨rfl,rfl⟩

theorem supported_bounds {P : Finset Plane} (hd : Diamond P)
    {u : Plane} (h : supported P u) :
    (-1 ≤ u.1+u.2 ∧ u.1+u.2 ≤ 1) ∧ (-1 ≤ u.1-u.2 ∧ u.1-u.2 ≤ 1) := by
  rcases h with h|h
  · exact ⟨hd.sums u h,hd.diffs u h⟩
  have h1 := hd.sums _ h
  have h2 := hd.diffs _ h
  simp only [Prod.fst_neg,Prod.snd_neg] at h1 h2
  constructor <;> constructor <;> linarith

/-- The supporting line of the symmetrized support contains only E and N. -/
theorem supported_boundary {P : Finset Plane} (ht : AxisTriples P) (hd : Diamond P)
    {u : Plane} (h : supported P u) (he : u.1+u.2 = 1) :
    u = (1,0) ∨ u = (0,1) := by
  have face (x y z : Plane) (t : ℝ) (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
      (ex : x.1+x.2=t) (ey : y.1+y.2=t) (ez : z.1+z.2=t) (hne : x ≠ y) :
      z = x ∨ z = y := by
    by_contra! hn
    apply not_lt_of_ge (ht 1 1 t one_ne_zero one_ne_zero)
    refine two_lt_card.mpr ⟨x,mem_filter.mpr ⟨hx,by simpa using ex⟩,
      y,mem_filter.mpr ⟨hy,by simpa using ey⟩,
      z,mem_filter.mpr ⟨hz,by simpa using ez⟩,hne,Ne.symm hn.1,Ne.symm hn.2⟩
  rcases h with h|h
  · exact face _ _ u 1 hd.east hd.north h (by norm_num) (by norm_num) he (by norm_num)
  have hf := face _ _ (-u) (-1) hd.west hd.south h (by norm_num) (by norm_num)
    (by simp only [Prod.fst_neg,Prod.snd_neg];linarith) (by norm_num)
  rcases hf with hh|hh
  · left; rw [←neg_neg u,hh];simp
  · right;rw [←neg_neg u,hh];simp

#print axioms exclude_mismatch
#print axioms supported_boundary
end
end OddProjectionResearch
