import CarrySplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Recover the two quadratic equations from a multiplicative relation
in a projective quotient. No separability or pairwise distinctness of
the four arguments is required beyond the two exclusions. -/

noncomputable section
open Polynomial
namespace SingerCarry

variable {K : Type*} [Field K] (σ : K →+* K) (hσ : ∀ x, σ (σ (σ x)) = x)

def first (w : K) := σ w - σ (σ w)
def middle (i l : K) := σ (σ i) * σ l + σ (σ l) * σ i
def param (t : K) := σ (σ t) / σ t

include hσ

theorem first_eval (i l t : K) (ht : t ≠ 0) :
    let N := first σ (t * i) * first σ (t * l)
    let r := param σ t
    let s := t / σ t
    let c := middle σ i l
    (z0 σ (i * l) c).eval r = N / (σ t) ^ 2 ∧
      z1 σ (i * l) c r s = σ N / (σ t) ^ 2 ∧
      z2 σ (i * l) c s = σ (σ N) / (σ t) ^ 2 := by
  have hz : σ t ≠ 0 := (map_ne_zero σ).mpr ht
  dsimp only
  simp only [z0, z1, z2, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_mul,
    first, middle, param, map_mul, map_add, map_sub, hσ]
  exact ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩

theorem from_relation (i j k l g : K) (hi : i ≠ 0) (hj : j ≠ 0)
    (hk : k ≠ 0) (hl : l ≠ 0) (hg : g ≠ 0)
    (h₁ : g * (i * l) / (j * k) ≠ σ (g * (i * l) / (j * k))) (h₂ : g ≠ σ g) :
    ∃ S : Finset K, S.card ≤ 12 ∧ ∀ t : K, t ≠ 0 →
      let N := first σ (t * i) * first σ (t * l)
      let D := first σ (t * j) * first σ (t * k)
      D ≠ 0 → N / (g * D) = σ (N / (g * D)) → param σ t ∈ S := by
  have h₂' : g ≠ σ (σ g) := by
    intro h
    exact h₂ ((congrArg σ h).trans (hσ g)).symm
  obtain ⟨S, hs, hr⟩ := split_bound σ (i * l) (middle σ i l) (j * k) (middle σ j k) g
    (mul_ne_zero hi hl) (mul_ne_zero hj hk) h₁ h₂'
  refine ⟨S, hs, ?_⟩
  intro t ht N D hd h
  have hh := h.trans (congrArg σ h)
  have hx := mul_ne_zero hg hd
  rw [map_div₀, div_eq_div_iff hx ((map_ne_zero σ).mpr hx), map_mul] at h
  rw [map_div₀, map_div₀, div_eq_div_iff hx ((map_ne_zero σ).mpr ((map_ne_zero σ).mpr hx)),
    map_mul, map_mul] at hh
  obtain ⟨h0, h1, h2⟩ := first_eval σ hσ i l t ht
  obtain ⟨k0, k1, k2⟩ := first_eval σ hσ j k t ht
  have hz : σ t ≠ 0 := (map_ne_zero σ).mpr ht
  apply hr (param σ t) (t / σ t)
  · rw [h1, k0, k1, h0]
    change g * (σ N / σ t ^ 2) * (D / σ t ^ 2) =
      σ g * (σ D / σ t ^ 2) * (N / σ t ^ 2)
    field_simp
    linear_combination -h
  · rw [h2, k0, k2, h0]
    change g * (σ (σ N) / σ t ^ 2) * (D / σ t ^ 2) =
      σ (σ g) * (σ (σ D) / σ t ^ 2) * (N / σ t ^ 2)
    field_simp
    linear_combination -hh

def tr (w : K) := w + σ w + σ (σ w)

theorem first_line (w : K) : tr σ (first σ w) = 0 ∧ tr σ (w * first σ w) = 0 := by
  simp only [tr, first, map_mul, map_sub, hσ]
  exact ⟨by ring, by ring⟩

theorem proportional {w a : K} (hw : w ≠ σ w) (ha : tr σ a = 0) (hb : tr σ (w * a) = 0) :
    a / first σ w = σ (a / first σ w) := by
  have hn : first σ w ≠ 0 := sub_ne_zero.mpr (fun h => hw (σ.injective h))
  rw [map_div₀, div_eq_div_iff hn ((map_ne_zero σ).mpr hn)]
  unfold tr at ha hb
  rw [map_mul, map_mul] at hb
  simp only [first, map_sub, hσ]
  linear_combination σ (σ w) * ha - hb

#print axioms first_eval
#print axioms from_relation
#print axioms first_line
#print axioms proportional

end SingerCarry
