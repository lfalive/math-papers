import Round
namespace FixedTotals
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 1700000

def SepCuts (A : Mat V) (c : V → ℕ) := ∀ S T : Finset V, Disjoint S T →
  ∑ i ∈ S, c i ≤ ∑ j ∈ T, c j + area A S Tᶜ

variable {A : Mat V} {c : V → ℕ}

lemma disj_iff (hs : Paired A) : Cuts A c ↔ SepCuts A c := by
  constructor
  · exact fun h S T _ => h S T
  intro h S T
  have hst : Disjoint (S \ T) (T \ S) := by
    rw [disjoint_left]
    exact fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have h0 := h _ _ hst
  let Z := S ∩ T
  have h1 : Disjoint (S \ T) Z := by
    rw [disjoint_left]
    exact fun _ hx hy => (mem_sdiff.mp hx).2 (mem_inter.mp hy).2
  have h2 : Disjoint (T \ S) Z := by
    rw [disjoint_left]
    exact fun _ hx hy => (mem_sdiff.mp hx).2 (mem_inter.mp hy).1
  have h3 : Disjoint Tᶜ Z := by
    rw [disjoint_left]
    exact fun _ hx hy => (mem_compl.mp hx) (mem_inter.mp hy).2
  have e1 : (S \ T) ∪ Z = S := by ext; simp [Z]
  have e2 : (T \ S) ∪ Z = T := by ext; simp [Z]; tauto
  have e3 : Tᶜ ∪ Z = (T \ S)ᶜ := by ext; simp [Z]; tauto
  have k1 := sum_union (f := c) h1
  have k2 := sum_union (f := c) h2
  rw [e1] at k1
  rw [e2] at k2
  have k3 := area_left (A := A) Tᶜ h1
  rw [e1] at k3
  rw [←e3,area_right _ h3,area_swap A hs _ Z] at h0
  have hm : area A Z (S \ T) ≤ area A Z Tᶜ :=
    area_mono (fun _ _ h => h) (Subset.refl _) (fun _ h => mem_compl.mpr (mem_sdiff.mp h).2)
  omega

theorem exact_factor (hs : Paired A) (hl : ∀ v, A v v) :
    (∃ D, Fits A D c ∧ Paired D) ↔ SepCuts A c :=
  (withLoops_iff hs hl).trans (disj_iff hs)

#print axioms exact_factor
end
end FixedTotals
