import MShells

open Finset Real Filter CoverBound PrimePairSieve PrimePairSieve.Banks
open scoped Topology
noncomputable section
namespace Pool

variable {P : ℕ → Finset ℕ} {k : ℕ → ℕ} {K r : ℝ} {A : Finset (Finset ℕ)} {d : ℕ}

lemma scales (hK : 0 < K) {s : ℝ} (hs : r < s) :
    ∃ θ : ℝ, 0 < θ ∧ θ*6 ≤ 1 ∧ K*(θ*6)^2 < θ*(s-r) := by
  let θ := min (1/6) ((s-r)/(72*K))
  have hθ : 0 < θ := lt_min (by norm_num) (div_pos (sub_pos.mpr hs) (by positivity))
  have ht : θ*(72*K) ≤ s-r := (le_div_iff₀ (by positivity : 0 < 72*K)).mp (min_le_right _ _)
  refine ⟨θ,hθ,by linarith only [show θ ≤ 1/6 from min_le_left _ _],?_⟩
  linarith only [mul_le_mul_of_nonneg_right ht hθ.le,mul_pos hθ (sub_pos.mpr hs)]

def rare (X : ℕ) (P : Finset ℕ) (k : ℕ) (r : ℝ) :=
  (P.powersetCard k).filter (fun B => ((miss X B).card:ℝ) ≤ r * X)

/-- Every subfamily below the finite-modulus benchmark has polynomially small frequency. -/
theorem typical (H : Sequence P k K) (hK : 0 < K) (hd : Even d) (h : ∀ S ∈ A, Shell d S)
    (hs : ∀ S ∈ A, ∀ T ∈ A, S ≠ T → Disjoint S T) (hr : r < profile d A K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      ((rare X (P X) (k X) r).card:ℝ) ≤ (P X).card.choose (k X) * (X:ℝ)^(-c) := by
  obtain ⟨s,h₁,h₂⟩ := exists_between hr
  obtain ⟨θ,hθ,hθ',hc⟩ := scales hK h₁
  let c := θ*(s-r) - K*(θ*6)^2
  refine ⟨c,sub_pos.mpr hc,?_⟩
  filter_upwards [estimate H hd h hs h₂,H.enough,H.cap,count_large,eventually_ge_atTop 2]
    with X hx hk hb hp hx'
  have hx0 : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 0 < log X := Real.log_pos (by exact_mod_cast hx')
  let t := θ*log X/X
  let D : ℝ := 6*X/log X
  have ht : 0 < t := by unfold t; positivity
  have he : t*D = θ*6 := by unfold t D; field_simp
  have hD (p : ℕ) (_ : p ∈ P X) : ((shifts X p).card:ℝ) ≤ D := by
    exact (Nat.cast_le.mpr card_image_le).trans ((le_div_iff₀ hL).mpr hp)
  have hf : rare X (P X) (k X) r ⊆ (P X).powersetCard (k X) := filter_subset _ _
  have hm (B : Finset ℕ) (hB : B ∈ rare X (P X) (k X) r) :
      ((rest (shifts X) (targets X) B).card:ℝ) ≤ r*X :=
    (Nat.cast_le.mpr (card_le_card (rest_miss (Subset.refl _)))).trans (mem_filter.mp hB).2
  refine (lower_tail (shifts X) (targets X) hk ht.le (he.le.trans hθ') hD (r*X) hf hm).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Real.rpow_def_of_pos hx0,exp_le_exp,he]
  have he' : t*(s*X-r*X) = θ*log X*(s-r) := by unfold t; field_simp
  change k X * (θ*6)^2 - t*(score X (P X) (k X) - r*X) ≤ _
  unfold c
  linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (θ*6)),
    he',
    mul_le_mul_of_nonneg_left hx ht.le]

end Pool
