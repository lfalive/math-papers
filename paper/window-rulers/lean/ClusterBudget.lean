import WindowPatchSum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

open Finset
open scoped Classical
noncomputable section
namespace ClusterLabel

variable {V : ℕ → Finset ℕ} {S T : Finset ℕ} {r h M : ℕ}
variable {E : ℕ → ℕ → ℕ}

def penalty (E : ℕ → ℕ → ℕ) (S : Finset ℕ) :=
  ∑ i ∈ S, ∑ j ∈ S, (E i j)^2

lemma penalty_subset (ht : T ⊆ S) : penalty E T ≤ penalty E S := by
  exact (sum_le_sum fun i _ => sum_le_sum_of_subset (f := fun j => (E i j)^2) ht).trans
    (sum_le_sum_of_subset ht)

lemma excess (hp : penalty E S ≤ h^2) (ht : T ⊆ S) :
    ∑ i ∈ T, ∑ j ∈ T, E i j ≤ h*T.card := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := T ×ˢ T) (f := fun ij => E ij.1 ij.2)
  rw [card_product,sum_product,sum_product] at hcs
  have hx := (penalty_subset ht).trans hp
  unfold penalty at hx
  have hs := hcs.trans (Nat.mul_le_mul_left _ hx)
  by_contra! hf
  have hl := Nat.mul_self_lt_mul_self hf
  rw [Nat.cast_id,sq,show T.card * T.card * h^2 = h * T.card * (h * T.card) by ring] at hs
  exact hl.not_ge hs

/-- Each distinct neighbour incurs a fixed cost M. Further restrictions
on the same pair are paid for by a separate square sum. -/
def charge (V : ℕ → Finset ℕ) (E : ℕ → ℕ → ℕ) (M : ℕ)
    (T : Finset ℕ) (i : ℕ) := M*(V i ∩ T).card + ∑ j ∈ T, E i j

theorem low_charge (hr : 0 < r) (hf : WindowPatches.forks V S ≤ r^3)
    (hp : penalty E S ≤ h^2) (ht : T ⊆ S) (hne : T.Nonempty) (M : ℕ) :
    ∃ i ∈ T, charge V E M T i ≤ M*(2*r)+h := by
  by_contra! hv
  have hu : ∑ _i ∈ T, (M*(2*r)+h) < ∑ i ∈ T, charge V E M T i :=
    sum_lt_sum_of_nonempty hne hv
  unfold charge at hu
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at hu
  have hh := WindowPatches.one_side hr hf ht
  unfold WindowPatches.total at hh
  apply hu.not_ge
  exact (Nat.add_le_add (Nat.mul_le_mul_left M hh) (excess hp ht)).trans_eq (by ring)

def Valid (A : ℕ → Finset ℤ) (ban : ℕ → ℕ → ℤ → Finset ℤ) (T : Finset ℕ)
    (f : ℕ → ℤ) := (∀ i ∈ T, f i ∈ A i) ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → f i ∉ ban i j (f j)

theorem extend {L : ℕ} (A : ℕ → Finset ℤ)
    (ban : ℕ → ℕ → ℤ → Finset ℤ)
    (hs : ∀ i j x y, x ∈ ban i j y ↔ y ∈ ban j i x)
    (hl : ∀ T ⊆ S, T.Nonempty → ∃ i ∈ T, ∀ f : ℕ → ℤ,
      ∑ j ∈ T, (ban i j (f j)).card ≤ L)
    (ha : ∀ i ∈ S, L < (A i).card) :
    ∃ f : ℕ → ℤ, Valid A ban S f := by
  suffices ∀ T ⊆ S, ∃ f : ℕ → ℤ, Valid A ban T f from this S (Subset.refl _)
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro ht
    rcases T.eq_empty_or_nonempty with he|hne
    · exact ⟨fun _ => 0, by simp [he,Valid]⟩
    obtain ⟨i,hi,hl⟩ := hl T ht hne
    obtain ⟨f,hf₁,hf₂⟩ := ih _ (erase_ssubset hi) ((erase_subset i T).trans ht)
    let used := T.biUnion (fun j => ban i j (f j))
    have hu : used.card ≤ L := card_biUnion_le.trans (hl f)
    obtain ⟨x,hx,hn⟩ := not_subset.mp
      (show ¬ A i ⊆ used from fun h =>
        (ha i (ht hi)).not_ge ((card_le_card h).trans hu))
    let g := Function.update f i x
    have hi' : g i = x := by simp [g]
    have hg : ∀ j, j ≠ i → g j = f j := fun j h => by simp [g,h]
    have hh : ∀ j ∈ T, j ≠ i → g i ∉ ban i j (g j) := by
      intro j hj he h
      rw [hi',hg j he] at h
      exact hn (mem_biUnion.mpr ⟨j,hj,h⟩)
    refine ⟨g,?_,?_⟩
    · intro j hj
      by_cases he : j = i
      · rwa [he,hi']
      rw [hg j he]
      exact hf₁ j (mem_erase.mpr ⟨he,hj⟩)
    intro j hj k hk hjk
    by_cases hji : j = i
    · subst j; exact hh k hk hjk.symm
    by_cases hki : k = i
    · subst k; exact fun h => hh j hj hji ((hs _ _ _ _).mp h)
    rw [hg j hji,hg k hki]
    exact hf₂ j (mem_erase.mpr ⟨hji,hj⟩) k (mem_erase.mpr ⟨hki,hk⟩) hjk

theorem complete (hr : 0 < r) (hf : WindowPatches.forks V S ≤ r^3)
    (hp : penalty E S ≤ h^2) (A : ℕ → Finset ℤ)
    (ban : ℕ → ℕ → ℤ → Finset ℤ)
    (hs : ∀ i j x y, x ∈ ban i j y ↔ y ∈ ban j i x)
    (hc : ∀ i ∈ S, ∀ j ∈ S, ∀ y,
      (ban i j y).card ≤ (if j ∈ V i then M else 0) + E i j)
    (ha : ∀ i ∈ S, M*(2*r)+h < (A i).card) :
    ∃ f : ℕ → ℤ, Valid A ban S f := by
  apply extend A ban hs _ ha
  intro T ht hne
  obtain ⟨i,hi,hl⟩ := low_charge hr hf hp ht hne M
  refine ⟨i,hi,fun f => le_trans ?_ hl⟩
  apply (sum_le_sum (s := T) fun j hj => hc i (ht hi) j (ht hj) (f j)).trans
  unfold charge
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul,
    Nat.mul_comm _ M]

end ClusterLabel
