import Mathlib

/- A one-sided oscillation is enough to separate a function from its smoothed
   values. No assumption on the rate of convergence to zero is needed. -/
namespace MertensEnvelope
variable {I : Type*} {D u R : I → ℝ}

structure Dip (D u : I → ℝ) : Prop where
  positive : ∀ t, 0 < u t
  vanishing : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ t, u t ≤ η → -D t ≤ ε
  bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, -D t ≤ B
  deep : ∀ C : ℝ, 0 < C → ∃ t, C * u t < -D t

theorem Dip.envelope (h : Dip D u) {C : ℝ} (hc : 0 < C) :
    ∃ S : ℝ, 0 < S ∧ (∀ t, -S-C*u t ≤ D t) ∧
      ∃ w, D w ≤ -S-3/4*C*u w := by
  let f : I → ℝ := fun t => -D t - C*u t
  obtain ⟨B,_,hb⟩ := h.bounded
  have ub : BddAbove (Set.range f) := by
    refine ⟨B,?_⟩
    rintro _ ⟨t,rfl⟩
    exact (sub_le_self _ (mul_pos hc (h.positive t)).le).trans (hb t)
  let S := sSup (Set.range f)
  have top (t : I) : f t ≤ S := le_csSup ub (Set.mem_range_self t)
  obtain ⟨t,ht⟩ := h.deep C hc
  have hs : 0 < S := lt_of_lt_of_le (sub_pos.mpr ht) (top t)
  refine ⟨S,hs,fun x => ?_,?_⟩
  · have := top x
    unfold f at this
    linarith
  obtain ⟨η,hη,hlim⟩ := h.vanishing (S/2) (by positivity)
  let ε := min (S/2) (C*η/4)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have ne : (Set.range f).Nonempty := ⟨f t,Set.mem_range_self t⟩
  obtain ⟨_,⟨w,rfl⟩,hw⟩ := exists_lt_of_lt_csSup ne (show S-ε < S by linarith)
  have h₁ : ε ≤ S/2 := min_le_left _ _
  have h₂ : ε ≤ C*η/4 := min_le_right _ _
  unfold f at hw
  have hw' : η < u w := by
    by_contra! hle
    linarith only [hlim w hle,hw,h₁,mul_pos hc (h.positive w)]
  exact ⟨w,by linarith only [hw,h₂,mul_lt_mul_of_pos_left hw' hc]⟩

/-- Pointwise lower bounds are passed through an averaging operation. The
    constant part is not amplified and the envelope penalty is contracted. -/
def Smoothed (D u R : I → ℝ) (K η : ℝ) :=
  ∀ (w : I), u w ≤ η → ∀ S C : ℝ, 0 < S → 0 < C → (∀ t, -S-C*u t ≤ D t) →
    -S-C*u w/4-K*u w ≤ R w

theorem Dip.separation (h : Dip D u) {K η : ℝ} (hη : 0 < η)
    (hr : Smoothed D u R K η) (M δ : ℝ) (hδ : 0 < δ) :
    ∃ w, u w ≤ δ ∧ D w + M*u w < R w := by
  obtain ⟨B,hB,hb⟩ := h.bounded
  let b := min η δ
  have hb' : 0 < b := lt_min hη hδ
  let C := max (2*B/b) (2*(M+K)) + 1
  have hC : 2*B/b < C := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have hM : 2*(M+K) < C := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  have hc : 0 < C := lt_of_le_of_lt (by positivity) hC
  obtain ⟨S,hs,hl,w,hw⟩ := h.envelope hc
  have hw' : u w ≤ b := by
    by_contra! hlt
    have he := (div_lt_iff₀ hb').mp hC
    linarith only [hb w,hw,hB,hs,he,mul_lt_mul_of_pos_left hlt hc]
  obtain ⟨he,hf⟩ := le_min_iff.mp hw'
  exact ⟨w,hf,by linarith only [hw,hr w he S C hs hc hl,mul_lt_mul_of_pos_right hM (h.positive w)]⟩

#print axioms Dip.envelope
#print axioms Dip.separation
end MertensEnvelope
