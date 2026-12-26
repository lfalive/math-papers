import Extend
import RulerLimit
namespace JointGrid.Multi
open Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type*}
open JointGrid.Rulers

variable {family : Type} [RulerLists family]

def pressure (r : ℕ) (T B : Finset ℕ) (i : B) :=
  expense (touch r T (pos B i)).card + load r (pos B) T i

def Thin (r : ℕ) (S : Finset ℕ) : Prop :=
  ∀ B ⊆ S, B.Nonempty → ∃ i : B, (choices (pos B i)).card ≤ pressure r (S \ B) B i

variable {S B T : Finset ℕ} {r : ℕ}

theorem enough (hd : Disjoint T B) (ht : Works r T)
    (h : ∀ i : B, pressure r T B i < (choices (pos B i)).card) :
    Works r (T ∪ B) := by
  obtain ⟨f,hf⟩ := ht
  have bound (i : B) : load r (pos B) T i < (residual r T f (pos B i)).card := by
    have hh := h i
    unfold pressure at hh
    have := residual_budget r (pos B i) T f
    omega
  obtain ⟨g,hg,_⟩ := extend hd hf bound
  exact ⟨g,hg⟩

lemma Critical_block (h : Critical r S) (hb : B ⊆ S)
    {f : ℕ → ℕ} (hf : Fits r f (S \ B)) :
    ∃ i : B, (residual r (S \ B) f (pos B i)).card ≤ load r (pos B) (S \ B) i := by
  by_contra! he
  obtain ⟨g,hg,_⟩ := extend (disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2) hf he
  rw [sdiff_union_of_subset hb] at hg
  exact h.1 ⟨g,hg⟩

theorem critical_thin (h : Critical r S) : Thin r S := by
  intro B hb hn
  have hlt : S \ B ⊂ S := by
    refine ⟨sdiff_subset,?_⟩
    obtain ⟨u,hu⟩ := hn
    exact fun hs => (mem_sdiff.mp (hs (hb hu))).2 hu
  obtain ⟨f,hf⟩ := h.2 _ hlt
  obtain ⟨i,hi⟩ := Critical_block h hb hf
  exact ⟨i,(residual_budget r (pos B i) (S \ B) f).trans (by unfold pressure;omega)⟩

theorem block_criterion {P : ℕ → Prop} :
    Global r P ↔ ∀ S : Finset ℕ, InRange r P S → S.Nonempty → Thin r S → Works r S := by
  constructor
  · intro h S hS _ _
    exact finite_criterion.mp h S hS
  intro h
  by_contra he
  obtain ⟨S,hS,hc⟩ := obstruction.mp he
  exact hc.1 (h S hS (critical_nonempty hc) (critical_thin hc))

#print axioms enough
#print axioms Critical_block
#print axioms critical_thin
#print axioms block_criterion
end
end JointGrid.Multi
