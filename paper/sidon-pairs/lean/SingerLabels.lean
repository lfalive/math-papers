import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Recovery from the cyclic difference coordinate, and stability of
the recovery under rounding. The existence of a perfect difference set
and the two auxiliary residue tests are inputs to this module. -/

noncomputable section
namespace SingerLabels
variable {G I : Type*} [AddCommGroup G]

/-- Unique nonzero ordered differences in a set of parameters. -/
def UniqueDiff (P : Set G) : Prop :=
  ∀ ⦃x y z w⦄, x ∈ P → y ∈ P → z ∈ P → w ∈ P →
    x ≠ y → x - y = z - w → x = z ∧ y = w

variable {P : Set G} (hP : UniqueDiff P)
include hP

theorem pure {x y z w : G} (hx : x ∈ P) (hy : y ∈ P)
    (hz : z ∈ P) (hw : w ∈ P) (h : x + y = z + w) :
    (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  by_cases h1 : x = z
  · exact .inl ⟨h1, add_left_cancel (h1 ▸ h : z + y = z + w)⟩
  have h2 : x - z = w - y := by
    rw [sub_eq_sub_iff_add_eq_add]
    exact h.trans (add_comm _ _)
  obtain ⟨e,f⟩ := hP hx hz hw hy h1 h2
  exact .inr ⟨e,f.symm⟩

/-- In the fixed-endpoint charge calculation, a mixed sum of two
different rows uniquely determines the otherwise free shift. -/
theorem mixedShift {a b c d a' b' c' d' v v' : G}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (ha' : a' ∈ P) (hb' : b' ∈ P) (hc' : c' ∈ P) (hd' : d' ∈ P)
    (hac : c ≠ a) (hdb : d ≠ b)
    (h1 : a - b + v = a' - b' + v') (h2 : c - d + v = c' - d' + v')
    (hz : a - d + v = a' - d' + v') : v = v' := by
  have h3 : d - b = d' - b' := calc
    _ = (a - b + v) - (a - d + v) := by abel
    _ = _ := by rw [h1,hz]; abel
  have h4 : c - a = c' - a' := calc
    _ = (c - d + v) - (a - d + v) := by abel
    _ = _ := by rw [h2,hz]; abel
  have he := (hP hd hb hd' hb' hdb h3).2
  have hf := (hP hc ha hc' ha' hac h4).2
  rw [he,hf] at h1
  exact add_left_cancel h1

theorem diffShift {a b c d a' b' c' d' v v' : G}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (ha' : a' ∈ P) (hb' : b' ∈ P) (hc' : c' ∈ P) (hd' : d' ∈ P)
    (hac : a ≠ c) (hdb : d ≠ b)
    (h1 : a - b + v = a' - b' + v') (h2 : c - d + v = c' - d' + v')
    (hz : a - c = a' - c') : v = v' := by
  have h3 : d - b = d' - b' := calc
    _ = (a - b + v) - (c - d + v) - (a - c) := by abel
    _ = _ := by rw [h1,h2,hz]; abel
  rw [(hP hd hb hd' hb' hdb h3).2, (hP ha hc ha' hc' hac hz).1] at h1
  exact add_left_cancel h1

def signed (k : I → Bool) (u : I → G) (i : I) : G := if k i then u i else -u i
def side (k : I → Bool) (i : I) : ℕ := if k i then 1 else 0

theorem decode (k : I → Bool) (u : I → G) (hu : ∀ i, u i ∈ P)
    (hinj : Function.Injective u)
    {i j r s : I} (hk : side k i + side k j = side k r + side k s)
    (eq : signed k u i + signed k u j = signed k u r + signed k u s) :
    (i = r ∧ j = s) ∨ (i = s ∧ j = r) := by
  have rest : ∀ {a b c d : I}, k a = true → k b = false →
      u a - u b = u c - u d → a = c ∧ b = d := by
    intro a b c d ha hb he
    have hne : u a ≠ u b := by
      intro h
      rw [hinj h,hb] at ha
      contradiction
    obtain ⟨h,h'⟩ := hP (hu _) (hu _) (hu _) (hu _) hne he
    exact ⟨hinj h, hinj h'⟩
  have both : u i + u j = u r + u s → (i = r ∧ j = s) ∨ (i = s ∧ j = r) := by
    intro h
    rcases pure hP (hu i) (hu j) (hu r) (hu s) h with ⟨x,y⟩|⟨x,y⟩
    · exact .inl ⟨hinj x,hinj y⟩
    · exact .inr ⟨hinj x,hinj y⟩
  cases hi : k i <;> cases hj : k j <;> cases hr : k r <;> cases hs : k s <;>
    simp [side,hi,hj,hr,hs] at hk <;> simp only [signed, hi, hj, hr, hs, Bool.false_eq_true,
      ↓reduceIte] at eq
  · exact both (by simpa only [neg_add, neg_neg] using congrArg Neg.neg eq)
  · rw [add_comm,add_comm (-u r)] at eq
    exact .inl (rest hj hi (show u j - u i = u s - u r from by simpa only [sub_eq_add_neg] using eq)).symm
  · rw [add_comm] at eq
    exact .inr (rest hj hi (show u j - u i = u r - u s from by simpa only [sub_eq_add_neg] using eq)).symm
  · rw [add_comm (-u r)] at eq
    exact .inr (rest hi hj (show u i - u j = u s - u r from by simpa only [sub_eq_add_neg] using eq))
  · exact .inl (rest hi hj (show u i - u j = u r - u s from by simpa only [sub_eq_add_neg] using eq))
  · exact both eq

omit hP

/-- The integer part of a close pair of equal-type label sums is
the same in every quotient coordinate. -/
theorem lattice (M : ℤ) (π : ℤ →+ G) (hm : π M = 0) (a b : ℤ)
    (h : dist ((a : ℝ) : AddCircle (M : ℝ)) ((b : ℝ) : AddCircle (M : ℝ)) < 1) :
    π a = π b := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq] at h
  let q : ℤ := round ((M : ℝ)⁻¹ * ((a : ℝ) - b))
  have he : |a - b - q*M| < (1 : ℤ) := by
    exact_mod_cast (show |(a : ℝ) - (b : ℝ) - (q : ℝ) * (M : ℝ)| < 1 from h)
  obtain ⟨h₁,h₂⟩ := abs_lt.mp he
  have hz : a-b = q • M := by simp only [zsmul_eq_mul, Int.cast_id]; omega
  exact sub_eq_zero.mp (by rw [← map_sub, hz, map_zsmul, hm, smul_zero])

/-- The forbidden residues 0 and 1 suffice everywhere on the
closed displacement interval, including its two boundary values. -/
theorem avoid_unit (D a : ℤ) (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (ha : ∀ z : ℤ, a - z*D ≠ 0 ∧ a - z*D ≠ 1) :
    1 ≤ dist ((a : ℝ) : AddCircle (D : ℝ)) (v : AddCircle (D : ℝ)) := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq]
  let z : ℤ := round ((D : ℝ)⁻¹ * ((a : ℝ) - v))
  change 1 ≤ |(a : ℝ) - v - (z : ℝ) * (D : ℝ)|
  obtain ⟨h₁,h₂⟩ := ha z
  rcases (show a-z*D ≤ -1 ∨ 2 ≤ a-z*D by omega) with h|h
  · have h' : (a : ℝ) - (z : ℝ) * D ≤ -1 := by exact_mod_cast h
    exact le_trans (by linarith only [h',hv]) (neg_le_abs _)
  · have h' : 2 ≤ (a : ℝ) - (z : ℝ) * D := by exact_mod_cast h
    exact le_trans (by linarith only [h',hv']) (le_abs_self _)

variable {T : Type*} [SeminormedAddCommGroup T]

def Separated (l : I → T) : Prop :=
  ∀ ⦃i j r s : I⦄, dist (l i + l j) (l r + l s) < 1 →
    (i = r ∧ j = s) ∨ (i = s ∧ j = r)

include hP in
theorem separated (k : I → Bool) (u : I → G) (hu : ∀ i, u i ∈ P)
    (hinj : Function.Injective u) (M : ℤ) (π : ℤ →+ G) (hm : π M = 0)
    (a : I → ℤ) (V : G)
    (base : ∀ i, π (a i) = signed k u i + V - side k i • V)
    (l : I → AddCircle (M : ℝ)) (off : ℕ → AddCircle (M : ℝ))
    (form : ∀ i j, l i + l j =
      (↑(↑(a i + a j) : ℝ) : AddCircle (M : ℝ)) + off (side k i + side k j))
    (axes : ∀ i j r s, dist (l i + l j) (l r + l s) < 1 →
      side k i + side k j = side k r + side k s) :
    Separated l := by
  intro i j r s he
  have hk := axes _ _ _ _ he
  rw [form,form,hk,dist_add_right] at he
  have e := lattice M π hm _ _ he
  have f (x y : I) : π (a x + a y) =
      signed k u x + signed k u y + (V+V - (side k x + side k y) • V) := by
    rw [map_add, base, base, add_smul]
    abel
  rw [f, f, hk] at e
  exact decode hP k u hu hinj hk (add_right_cancel e)

theorem recover_diff {l : I → T} (hl : Separated l) {i j r s : I} (hij : i ≠ j)
    (h : dist (l i - l j) (l r - l s) < 1) : i = r ∧ j = s := by
  have he : dist (l i + l s) (l r + l j) < 1 := by
    rw [dist_eq_norm] at h ⊢
    rwa [show l i + l s - (l r + l j) = l i - l j - (l r - l s) by abel]
  rcases hl he with ⟨x,y⟩|⟨x,_⟩
  · exact ⟨x,y.symm⟩
  · exact False.elim (hij x)

/-- Two qualifying pairs, including pairs from different choices,
cannot realize the same projected sum at different positions. -/
theorem robust {l : I → T} (hl : Separated l) {i j r s : I} {a b c d : T}
    (ha : dist a (l i) < 1/4) (hb : dist b (l j) < 1/4)
    (hc : dist c (l r) < 1/4) (hd : dist d (l s) < 1/4)
    (he : a+b = c+d) : (i = r ∧ j = s) ∨ (i = s ∧ j = r) := by
  apply hl
  have x := dist_add_add_le a b (l i) (l j)
  have y := dist_add_add_le c d (l r) (l s)
  rw [he, dist_comm] at x
  linarith only [x,y,ha,hb,hc,hd, dist_triangle (l i+l j) (c+d) (l r+l s)]

#print axioms mixedShift
#print axioms diffShift
#print axioms decode
#print axioms lattice
#print axioms avoid_unit
#print axioms separated
#print axioms recover_diff
#print axioms robust
end SingerLabels
