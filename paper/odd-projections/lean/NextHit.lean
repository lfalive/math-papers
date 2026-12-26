import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
namespace StackWindows
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


/-- The first later level on the same projection fiber. -/
def follow (A K : Finset ℝ) (r x a : ℝ) : Finset ℝ :=
  K.filter fun b => a < b ∧ x-r*(b-a) ∈ A

def endpoints (K : Finset ℝ) : Finset (ℝ × ℝ) :=
  (K ×ˢ K).filter fun p => p.1 < p.2

def inside (K : Finset ℝ) (a b : ℝ) : Finset ℝ :=
  (K.filter fun t => a < t ∧ t < b).image fun t => t-a

abbrev Word := ℝ × Finset ℝ

def shape (K : Finset ℝ) (e : ℝ × ℝ) : Word :=
  (e.2-e.1, inside K e.1 e.2)

def visible (A : Finset ℝ) (r : ℝ) (w : Word) : Finset ℝ :=
  A.filter fun x => x-r*w.1 ∈ A ∧ ∀ t ∈ w.2, x-r*t ∉ A

def project (r : ℝ) (p : ℝ × ℝ) : ℝ := p.1+r*p.2

variable {A K : Finset ℝ} {r x a b : ℝ}

lemma first_hit (ha : a ∈ K) (hx : x ∈ A) :
    (a,b) ∈ endpoints K ∧ x ∈ visible A r (shape K (a,b)) ↔
    b ∈ follow A K r x a ∧ ∀ t ∈ follow A K r x a, b ≤ t := by
  constructor
  · rintro ⟨he,he'⟩
    obtain ⟨h1,h2⟩ := mem_filter.mp he
    obtain ⟨_,h3,h4⟩ := mem_filter.mp he'
    refine ⟨mem_filter.mpr ⟨(mem_product.mp h1).2,h2,h3⟩,?_⟩
    intro t ht
    obtain ⟨ht,ha',hx'⟩ := mem_filter.mp ht
    by_contra! hn
    exact h4 (t-a) (mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,ha',hn⟩,rfl⟩) hx'
  rintro ⟨hb,h⟩
  obtain ⟨hb,hab,hb'⟩ := mem_filter.mp hb
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab⟩,mem_filter.mpr ⟨hx,hb',?_⟩⟩
  intro t ht h'
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  obtain ⟨hu,hau,hub⟩ := mem_filter.mp hu
  exact hub.not_ge (h _ (mem_filter.mpr ⟨hu,hau,h'⟩))

lemma same (r x a b : ℝ) : project r (x,a) = project r (x-r*(b-a),b) := by
  unfold project
  ring

lemma same_iff {y : ℝ} : project r (x,a) = project r (y,b) ↔ x-r*(b-a)=y := by
  rw [same r x a b]
  simp [project]

def hits (A K : Finset ℝ) (r : ℝ) :=
  (A ×ˢ K).filter fun p => (follow A K r p.1 p.2).Nonempty

#print axioms first_hit
#print axioms same_iff
end
end StackWindows
