import FourLayerWidthCriterion
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1200000


structure Four where
  P : ℕ → Finset (ℝ × ℝ)
  hp : ∀ i, (P i).Nonempty
  h : ℕ → ℝ
  inc : ∀ i < 3, h i < h (i+1)
  left : ℝ × ℝ
  right : ℝ × ℝ
  first : P 0 = {left}
  last : P 3 = {right}

namespace FourStack
variable (S : Four)


def body : Finset P3 := (range 4).biUnion (fun i =>
    (S.P i).image (fun y => (!₂[y.1,y.2,S.h i] : P3)))
def wins : Prop := ∃ u : P3, u ≠ 0 ∧ Odd ((body S).image (fun p => inner ℝ p u)).card

def f (θ : ℝ) (p : ℝ × ℝ) := Real.cos θ * p.1 + Real.sin θ * p.2
def U := layerSupportMax S.P S.hp
def L := layerSupportMin S.P S.hp
def R := interfaceSupport S.P S.hp S.h
def levels (θ : ℝ) (i : ℕ) := (S.P i).image (f θ)
def move (θ t : ℝ) (i : ℕ) := (levels S θ i).image (fun z => z + t*S.h i)

lemma fcont (p : ℝ × ℝ) : Continuous (fun θ => f θ p) := by unfold f;fun_prop
lemma opp (θ : ℝ) (p : ℝ × ℝ) : f (θ + Real.pi) p = -f θ p := by
  simp only [f,Real.sin_add_pi,Real.cos_add_pi]
  ring

lemma fpi (p : ℝ × ℝ) : f Real.pi p = -f 0 p := by simpa using opp 0 p
lemma circle (θ : ℝ) : Real.cos θ ≠ 0 ∨ Real.sin θ ≠ 0 := by
  by_contra! h
  have he := Real.sin_sq_add_cos_sq θ
  rw [h.1,h.2] at he
  norm_num at he

lemma upper (i : ℕ) (θ : ℝ) : U S i θ ∈ levels S θ i := by
  obtain ⟨p,hp,e⟩ := exists_mem_eq_sup' (S.hp i) (f θ)
  exact mem_image.mpr ⟨p,hp,e.symm⟩

lemma lower (i : ℕ) (θ : ℝ) : L S i θ ∈ levels S θ i := by
  obtain ⟨p,hp,e⟩ := exists_mem_eq_inf' (S.hp i) (f θ)
  exact mem_image.mpr ⟨p,hp,e.symm⟩

lemma bounds (i : ℕ) (θ : ℝ) (z : ℝ) (hz : z ∈ levels S θ i) :
    L S i θ ≤ z ∧ z ≤ U S i θ := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  exact ⟨inf'_le (f θ) hp,le_sup' (f θ) hp⟩

lemma reverseU (i : ℕ) (θ : ℝ) : U S i (θ + Real.pi) = - L S i θ := by
  obtain ⟨p,hp,ep⟩ := mem_image.mp (upper S i (θ + Real.pi))
  obtain ⟨q,hq,eq⟩ := mem_image.mp (lower S i θ)
  have h1 := (bounds S i θ _ (mem_image.mpr ⟨p,hp,rfl⟩)).1
  have h2 := (bounds S i (θ + Real.pi) _ (mem_image.mpr ⟨q,hq,rfl⟩)).2
  rw [opp] at ep h2
  linarith

lemma reverseL (i : ℕ) (θ : ℝ) : L S i (θ + Real.pi) = - U S i θ := by
  obtain ⟨p,hp,ep⟩ := mem_image.mp (lower S i (θ + Real.pi))
  obtain ⟨q,hq,eq⟩ := mem_image.mp (upper S i θ)
  have h1 := (bounds S i θ _ (mem_image.mpr ⟨p,hp,rfl⟩)).2
  have h2 := (bounds S i (θ + Real.pi) _ (mem_image.mpr ⟨q,hq,rfl⟩)).1
  rw [opp] at ep h2
  linarith

theorem Rcont (i : ℕ) : Continuous (R S i) := by
  have hu : Continuous (U S i) := Continuous.finset_sup'_apply (S.hp i) (fun p _ => fcont p)
  have hl : Continuous (L S (i+1)) := Continuous.finset_inf'_apply (S.hp (i+1)) (fun p _ => fcont p)
  exact (hu.sub hl).div_const _

theorem Ropp (i : ℕ) (θ : ℝ) :
    R S i (θ + Real.pi) = (U S (i+1) θ - L S i θ)/(S.h (i+1)-S.h i) := by
  change (U S i _ - L S (i+1) _)/_ = _
  rw [reverseU,reverseL]
  ring

#print axioms Rcont
#print axioms Ropp
end FourStack
end
end OddProjectionResearch
