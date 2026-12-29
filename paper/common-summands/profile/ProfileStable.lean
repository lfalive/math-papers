import ProfileTransfer
namespace ShortProfile
open Finset
open scoped Classical

noncomputable def keep (S : Finset ℕ) (D : ℕ → ℝ) (b τ : ℝ) := S.filter (fun i => b ≤ D i + τ)
variable {S : Finset ℕ} {D : ℕ → ℝ} {b τ a δ F L : ℝ}

def typical (S : Finset ℕ) (D : ℕ → ℝ) (a δ F : ℝ) :=
  (((S.filter (fun i => δ < |D i-a|)).card) : ℝ) ≤ F

theorem most (h : typical S D a δ F) (hb : b ≤ a+τ-δ) :
    (S.card:ℝ) - (keep S D b τ).card ≤ F := by
  have he : S ⊆ keep S D b τ ∪ S.filter (fun i => δ < |D i-a|) := by
    intro i hi
    by_cases ht : δ < |D i-a|
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hi,ht⟩))
    have := (abs_le.mp (le_of_not_gt ht)).1
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨hi,by linarith⟩))
  apply le_trans _ h
  rw [sub_le_iff_le_add',← Nat.cast_add]
  exact Nat.cast_le.mpr ((card_le_card he).trans (card_union_le _ _))

theorem few (h : typical S D a δ F) (hb : a+τ+δ < b) : ((keep S D b τ).card:ℝ) ≤ F := by
  have he : keep S D b τ ⊆ S.filter (fun i => δ < |D i-a|) := by
    intro i hi
    obtain ⟨hs,hb'⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hs,lt_of_lt_of_le (by linarith) (le_abs_self _)⟩
  exact le_trans (Nat.cast_le.mpr (card_le_card he)) h

theorem stable_gate (h : typical S D a δ F) (hL : 0 ≤ L)
    (hmin : (S.card:ℝ) ≤ (S.card-F)*L) (hmax : F*L < S.card) :
    (b ≤ a+τ-δ → (S.card:ℝ) ≤ (keep S D b τ).card * L) ∧
    ((S.card:ℝ) ≤ (keep S D b τ).card * L → b ≤ a+τ+δ) := by
  constructor
  · intro hb
    have ht := most h hb
    exact le_trans hmin (mul_le_mul_of_nonneg_right (by linarith) hL)
  intro hu
  by_contra! hh
  exact (not_le_of_gt hmax) (hu.trans (mul_le_mul_of_nonneg_right (few h hh) hL))

theorem profile_gate {κ : Type} {X : Finset κ} {H : ℕ} (h : Estimate S X H D a δ F)
    (hL : 0 ≤ L) (hmin : (S.card:ℝ) ≤ (S.card-F)*L) (hmax : F*L < S.card) :
    (b ≤ a+τ-δ → (S.card:ℝ) ≤ (keep S D b τ).card * L) ∧
    ((S.card:ℝ) ≤ (keep S D b τ).card * L → b ≤ a+τ+δ) :=
  stable_gate (transfer S X h) hL hmin hmax

#print axioms most
#print axioms few
#print axioms profile_gate
end ShortProfile
