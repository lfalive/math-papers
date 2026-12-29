import ProfileDifference
namespace ShortProfile
open Finset
open scoped Classical

variable {κ : Type} (S : Finset ℕ) (X : Finset κ)
variable {H : ℕ} {f g : ℕ → κ → ℝ} {M A : ℕ → ℝ} {e : ℝ}

def rowCost (S : Finset ℕ) (H : ℕ) (A : ℕ → ℝ) (e : ℝ) :=
  2 * (∑ d ∈ range (H+1), A d) + S.card * (3*e)

theorem fixed_column (h : Inputs S X H f g M A e) (he : 0 ≤ e) (v : κ → ℝ) :
    (∑ i ∈ S, (inner X (f i) v - inner X (g i) v)^2) ≤
      (∑ j ∈ X, v j^2) * rowCost S H A e := by
  have hh (i : ℕ) : inner X (f i) v - inner X (g i) v = inner X (residual f g i) v := by
    simp only [inner,residual,sub_mul,sum_sub_distrib]
  simp_rw [hh]
  refine bessel S X (residual f g) v ?_ (fun i hi => cost S A i X h hi)
  exact add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun d _ => h.nonneg d))
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) he))

/-- The model may have a separate exceptional set. Abstracting the deterministic
conversion back to unweighted counts keeps both losses visible. -/
structure Estimate (S : Finset ℕ) (X : Finset κ) (H : ℕ) (D : ℕ → ℝ) (a : ℝ) (δ F : ℝ) where
  f : ℕ → κ → ℝ
  g : ℕ → κ → ℝ
  v : κ → ℝ
  approx : ℕ → ℝ
  error : ℕ → ℝ
  e : ℝ
  t : ℝ
  exc : Finset ℕ
  correlation : Inputs S X H f g approx error e
  ne : 0 ≤ e
  pos : 0 < t
  convert : ∀ i ∈ S, i ∉ exc → |inner X (f i) v - inner X (g i) v| ≤ t → |D i-a| ≤ δ
  budget : (∑ j ∈ X, v j^2) * rowCost S H error e ≤ (F - exc.card) * t^2

theorem transfer {D : ℕ → ℝ} {a δ F : ℝ} (w : Estimate S X H D a δ F) :
    (((S.filter (fun i => δ < |D i-a|)).card):ℝ) ≤ F := by
  let bad := S.filter (fun i => δ < |D i-a|)
  let U := bad \ w.exc
  let G (i : ℕ) := (inner X (w.f i) w.v - inner X (w.g i) w.v)^2
  have hu : U ⊆ S := sdiff_subset.trans (filter_subset _ _)
  have h : (U.card:ℝ)*w.t^2 ≤ (∑ i ∈ U, G i) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    have ht := (mem_filter.mp h₁).2
    have hg := lt_of_not_ge fun h' => ht.not_ge (w.convert i (hu hi) h₂ h')
    unfold G
    rw [← sq_abs (inner X (w.f i) w.v - inner X (w.g i) w.v)]
    exact pow_le_pow_left₀ w.pos.le hg.le 2
  have he := sum_le_sum_of_subset_of_nonneg hu (f:=G) (fun _ _ _ => sq_nonneg _)
  have hv := (h.trans he).trans ((fixed_column S X w.correlation w.ne w.v).trans w.budget)
  have hc := le_of_mul_le_mul_right hv (pow_pos w.pos 2)
  have hj : (bad.card:ℝ) ≤ U.card + (w.exc.card:ℝ) := by
    have ha : bad ⊆ U ∪ w.exc := by
      intro i hi
      by_cases hn : i ∈ w.exc
      · exact mem_union.mpr (.inr hn)
      exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hi,hn⟩))
    exact_mod_cast (card_le_card ha).trans (card_union_le _ _)
  exact hj.trans (le_sub_iff_add_le.mp hc)

#print axioms fixed_column
#print axioms transfer
end ShortProfile
