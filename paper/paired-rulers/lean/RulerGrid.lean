import Affine
import RulerResidual
open Finset Polynomial
open scoped Classical
noncomputable section
namespace JointGrid.Rulers

def slope (e : Eqn) := -(e.2.1:ℝ)/(e.1:ℝ)
def cuts (s : Finset Eqn) (A B : Finset ℕ) :=
  s.filter fun e => ∃ x ∈ A, ∃ y ∈ B, e.1*(x:ℤ)+e.2.1*(y:ℤ) = e.2.2

structure Bottleneck (s : Finset Eqn) (A B : Finset ℕ) : Prop where
  row : A.card ≤ s.card
  col : B.card ≤ s.card
  total : A.card+B.card ≤ s.card+2
  equality : A.card+B.card = s.card+2 →
    (direction s slope).coeff (A.card-1) = 0

theorem cover_grid {s : Finset Eqn} {A B : Finset ℕ} (hu : proper s)
    (ha : 0 < A.card) (hb : 0 < B.card)
    (h : ∀ x ∈ A, ∀ y ∈ B, ¬miss s x y) :
    Bottleneck (cuts s A B) A B := by
  let u := cuts s A B
  have hs (e) (he : e ∈ u) := hu e (mem_filter.mp he).1
  have hm (e) (he : e ∈ u) : slope e ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr (hs e he).2))
      (Int.cast_ne_zero.mpr (hs e he).1)
  let t (e : Eqn) := (e.2.2:ℝ)/(e.1:ℝ)
  let X := A.image fun i : ℕ => (i:ℝ)
  let Y := B.image fun j : ℕ => (j:ℝ)
  have hX : X.card = A.card := card_image_of_injective A (Nat.cast_injective (R:=ℝ))
  have hY : Y.card = B.card := card_image_of_injective B (Nat.cast_injective (R:=ℝ))
  have bad (i j : ℕ) (hij : i+j=u.card) (hi : i<A.card) (hj : j<B.card)
      (hc : (direction u slope).coeff i ≠ 0) : False := by
    obtain ⟨x,hx,y,hy,he⟩ := avoid_of_coeff X Y u slope t hm
      ⟨i,j,hij,hX.symm ▸ hi,hY.symm ▸ hj,hc⟩
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
    apply h a ha' b hb'
    intro e hs' eq
    have he' : e ∈ u := mem_filter.mpr ⟨hs',a,ha',b,hb',eq⟩
    apply he e he'
    have hf : (e.1:ℝ)*a+(e.2.1:ℝ)*b = (e.2.2:ℝ) := by exact_mod_cast eq
    have hn0 := Int.cast_ne_zero (α:=ℝ) |>.mpr (hs e he').1
    dsimp [slope,t]
    field_simp
    linarith
  obtain ⟨_,h0,_,hd,_⟩ := properties u slope hm
  change Bottleneck u A B
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! hh
    apply bad u.card 0 (by omega) hh hb
    rw [←hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro e; simp [e] at h0)
  · exact Nat.le_of_not_gt fun hh => bad 0 u.card (by omega) ha hh h0
  · by_contra! hh
    obtain ⟨i,j,hij,hi,hj,hc⟩ := fits u slope hm _ _ ha hb (by omega)
    exact bad i j hij hi hj hc
  intro he
  by_contra hc
  exact bad (A.card-1) (B.card-1) (by omega) (by omega) (by omega) hc

#print axioms cover_grid
end JointGrid.Rulers
