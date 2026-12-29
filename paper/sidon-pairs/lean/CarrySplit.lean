import CarryElim

/-! Algebraic elimination in the three Frobenius coordinates.
The inputs u, v below denote products of *inverse* representatives. -/

noncomputable section
open Polynomial
namespace SingerCarry

variable {K : Type*} [Field K] (σ : K →+* K)

def z0 (u c : K) : K[X] := C (σ u) - C c * X + C (σ (σ u)) * X ^ 2

theorem z0_deg (u c : K) : (z0 σ u c).natDegree ≤ 2 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_C_mul_X_pow_le _ 2))
  exact (natDegree_sub_le _ _).trans <| max_le (by simp)
    ((natDegree_C_mul_le _ _).trans (by simp))

def fquad (u c v d g : K) : Quad K :=
  let m := z0 σ v d
  let n := z0 σ u c
  ⟨C (g * u) * m - C (σ g * v) * n,
   (C (σ g * σ d) * n - C (g * σ c) * m) * X,
   (C (g * σ (σ u)) * m - C (σ g * σ (σ v)) * n) * X ^ 2⟩

def qquad (u c v d g : K) : Quad K :=
  let m := z0 σ v d
  let n := z0 σ u c
  ⟨C (g * u) * m - C (σ (σ g) * v) * n,
   C (σ (σ g) * σ (σ d)) * n - C (g * σ (σ c)) * m,
   C (g * σ u) * m - C (σ (σ g) * σ v) * n⟩

theorem zsub_deg (a u c b v d : K) :
    (C a * z0 σ u c - C b * z0 σ v d).natDegree ≤ 2 := by
  exact (natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (z0_deg σ _ _))
    ((natDegree_C_mul_le _ _).trans (z0_deg σ _ _)))

theorem fquad_deg (u c v d g : K) : (fquad σ u c v d g).bound 4 := by
  exact ⟨(zsub_deg σ _ _ _ _ _ _).trans (by decide),
    natDegree_mul_le.trans ((add_le_add (zsub_deg σ _ _ _ _ _ _)
      (show (X : K[X]).natDegree ≤ 2 by simp))),
    natDegree_mul_le.trans (add_le_add (zsub_deg σ _ _ _ _ _ _) (natDegree_X_pow_le 2))⟩

theorem qquad_deg (u c v d g : K) : (qquad σ u c v d g).bound 2 :=
  ⟨zsub_deg σ _ _ _ _ _ _, zsub_deg σ _ _ _ _ _ _, zsub_deg σ _ _ _ _ _ _⟩

def z1 (u c r s : K) := σ (σ u) * r ^ 2 - σ c * r * s + u * s ^ 2

def z2 (u c s : K) := u * s ^ 2 - σ (σ c) * s + σ u

theorem fquad_eval (u c v d g r s : K) :
    (fquad σ u c v d g).atPair r s =
      g * z1 σ u c r s * (z0 σ v d).eval r -
        σ g * z1 σ v d r s * (z0 σ u c).eval r := by
  simp only [Quad.atPair, fquad, eval_mul, eval_sub, eval_C, eval_X, eval_pow, z1]
  ring

theorem qquad_eval (u c v d g r s : K) :
    (qquad σ u c v d g).atPair r s =
      g * z2 σ u c s * (z0 σ v d).eval r -
        σ (σ g) * z2 σ v d s * (z0 σ u c).eval r := by
  simp only [Quad.atPair, qquad, eval_mul, eval_sub, eval_C, z2]
  ring

theorem split_bound (u c v d g : K) (hu : u ≠ 0) (hv : v ≠ 0)
    (h1 : g * u / v ≠ σ (g * u / v)) (h2 : g ≠ σ (σ g)) :
    ∃ S : Finset K, S.card ≤ 12 ∧ ∀ r s : K,
      g * z1 σ u c r s * (z0 σ v d).eval r = σ g * z1 σ v d r s * (z0 σ u c).eval r →
      g * z2 σ u c s * (z0 σ v d).eval r = σ (σ g) * z2 σ v d s * (z0 σ u c).eval r →
      r ∈ S := by
  have ha : (fquad σ u c v d g).a.eval 0 ≠ 0 := by
    simp only [fquad, z0, eval_mul, eval_sub, eval_add, eval_pow, eval_C, eval_X,
      zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, sub_zero, sub_ne_zero]
    rw [map_div₀, map_mul, ne_eq, div_eq_div_iff hv ((map_ne_zero σ).mpr hv)] at h1
    rw [mul_right_comm (σ g) v (σ u)]
    exact h1
  have hd : (qquad σ u c v d g).c.eval 0 ≠ 0 := by
    simp only [qquad, z0, eval_mul, eval_sub, eval_add, eval_pow, eval_C, eval_X,
      zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, sub_zero]
    rw [show g * σ u * σ v - σ (σ g) * σ v * σ u = (g - σ (σ g)) * σ u * σ v by ring]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h2) ((map_ne_zero σ).mpr hu))
      ((map_ne_zero σ).mpr hv)
  obtain ⟨S, hs, hr⟩ := Quad.candidates (fquad_deg σ u c v d g) (qquad_deg σ u c v d g)
    ha (by simp [fquad]) (by simp [fquad]) hd
  refine ⟨S, hs, ?_⟩
  intro r s hf hq
  exact hr r s (by rw [fquad_eval, sub_eq_zero]; exact hf)
    (by rw [qquad_eval, sub_eq_zero]; exact hq)

#print axioms fquad_eval
#print axioms qquad_eval
#print axioms split_bound

end SingerCarry
