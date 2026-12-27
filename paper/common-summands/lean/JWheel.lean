import PrimePairSieve

open Finset Filter Real PrimePairSieve
noncomputable section
namespace ShiftBatch.Wheel

def rate (q : ℕ) := (q:ℝ)⁻¹
def wt (S : Finset ℕ) := ∏ q ∈ S, rate q
def mass (P : Finset ℕ) (D : ℕ) := ∑ S ∈ trunc P D, wt S
lemma wt_nn (S : Finset ℕ) : 0 ≤ wt S := prod_nonneg fun _ _ => by unfold rate; positivity

def total (P : Finset ℕ) := ∏ q ∈ P, (1 + rate q)
def budget (P : Finset ℕ) := ∑ q ∈ P, 1 / ((q:ℝ)+1) * log q
def moment (P : Finset ℕ) := ∑ S ∈ P.powerset, wt S * log (period S)

lemma total_eq (P : Finset ℕ) : total P = ∑ S ∈ P.powerset, wt S :=
  prod_one_add _

lemma moment_eq {P : Finset ℕ} (hp : ∀ q ∈ P, q.Prime) :
    moment P = total P * budget P := by
  induction P using Finset.induction_on with
  | empty => simp [moment,total,budget,period]
  | @insert q P hq ih =>
    have hs : ∀ j ∈ P, j.Prime := fun j h => hp j (mem_insert_of_mem h)
    have hq' := hp q (mem_insert_self _ _)
    have hstep (S) (hS : S ∈ P.powerset) :
        wt (insert q S) * log (period (insert q S)) =
          rate q * log q * wt S + rate q * (wt S * log (period S)) := by
      have nq : q ∉ S := fun e => hq (mem_powerset.mp hS e)
      have sp := positive (S:=S) (fun j h => hs j (mem_powerset.mp hS h))
      rw [show wt (insert q S) = rate q * wt S from prod_insert nq,
        show period (insert q S) = q * period S from prod_insert nq,
        Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr hq'.ne_zero) (by positivity)]
      ring
    have ratio : (1+rate q)*(1/((q:ℝ)+1)) = rate q := by
      have h : 0 < (q:ℝ) := Nat.cast_pos.mpr hq'.pos
      unfold rate
      field_simp
    rw [moment,sum_powerset_insert hq,sum_congr (s₁:=P.powerset) (f:=fun S =>
      wt (insert q S) * log (period (insert q S))) rfl hstep,
      sum_add_distrib,← mul_sum,← mul_sum,← total_eq]
    change moment P + (rate q * log q * total P + rate q * moment P) = _
    rw [ih hs,show total (insert q P) = (1+rate q)*total P from prod_insert hq,
      show budget (insert q P) = 1/((q:ℝ)+1)*log q + budget P from sum_insert hq]
    linear_combination -(log q * total P) * ratio

lemma trunc_keeps_half {Y : ℕ} (hy : 1 < Y) {P : Finset ℕ} (hs : P ⊆ Y.primesLE) :
    total P ≤ 2 * mass P (Y^8) := by
  have hp' : ∀ q ∈ P, q.Prime := fun q h => (Nat.mem_primesLE.mp (hs h)).2
  have tn : 0 ≤ total P :=
    prod_nonneg fun q _ => by unfold rate; positivity
  have mom : moment P ≤ total P * (4 * log Y) := by
    rw [moment_eq hp']
    apply mul_le_mul_of_nonneg_left _ tn
    refine le_trans ?_ (prime_budget (by omega) hs)
    apply sum_le_sum
    intro q hq
    have hx : 0 < (q:ℝ) := Nat.cast_pos.mpr (hp' q hq).pos
    apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg _)
    field_simp
    linarith
  have cover (S) (h : S ∈ P.powerset) :
      wt S * (8 * log Y) ≤ wt S * log (period S) +
      (if period S ≤ Y^8 then wt S else 0) * (8 * log Y) := by
    have nn := wt_nn S
    split
    · exact le_add_of_nonneg_left (mul_nonneg nn (log_natCast_nonneg _))
    next e =>
      rw [zero_mul,add_zero]
      apply mul_le_mul_of_nonneg_left _ nn
      have a := log_le_log (show 0 < ((Y^8:ℕ):ℝ) by positivity)
        (show ((Y^8:ℕ):ℝ) ≤ period S by exact_mod_cast (not_le.mp e).le)
      simpa [log_pow] using a
  have le := sum_le_sum cover
  rw [sum_add_distrib,← sum_mul,← sum_mul,← sum_filter,← total_eq] at le
  change total P * (8 * log Y) ≤ moment P + mass P (Y^8) * (8 * log Y) at le
  apply le_of_mul_le_mul_right _ (show 0 < log Y from log_pos (by exact_mod_cast hy))
  linarith

lemma mass_le {P : Finset ℕ} (hp : Good P) (D : ℕ) :
    mass P D ≤ 1 + log D := by
  have hh := harmonic_le_one_add_log D
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  have hg (S) (h : S ∈ trunc P D) : Good S := fun q hq => hp q (trunc_sub h hq)
  have hi : Set.InjOn period (trunc P D : Set (Finset ℕ)) :=
    fun S hs T ht => unique_product (hg S hs) (hg T ht)
  have hl : (trunc P D).image period ⊆ Icc 1 D :=
    image_subset_iff.mpr fun S h => mem_Icc.mpr ⟨positive (hg S h),(mem_filter.mp h).2⟩
  apply le_trans _ hh
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (q:ℝ)⁻¹) hl (fun _ _ _ => by positivity)
  rw [sum_image hi] at h
  simpa only [mass,wt,rate,period,Nat.cast_prod,prod_inv_distrib] using h

lemma small {Y : ℕ} (hy : 1 < Y) {P : Finset ℕ} (hs : P ⊆ Y.primesLE) :
    (∏ q ∈ P, euler q) ≤ (2*(1+8*log Y))^2 := by
  have good : Good P := fun q h => (Nat.mem_primesLE.mp (hs h)).2
  have hl := (trunc_keeps_half hy hs).trans
    (mul_le_mul_of_nonneg_left (mass_le good (Y^8)) (by norm_num))
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat] at hl
  have ht : 0 ≤ total P := prod_nonneg fun _ _ => by unfold rate; positivity
  apply le_trans _ (pow_le_pow_left₀ ht hl 2)
  unfold total
  rw [← prod_pow]
  apply prod_le_prod₀ (fun q hq => (euler_bounds (good q hq)).1)
  intro q hq
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast (good q hq).two_le
  have hq0 : 0 < (q:ℝ) := by linarith
  have hq1 : 0 < 1-(q:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  unfold euler rate
  rw [inv_le_iff_one_le_mul₀ hq1]
  field_simp
  nlinarith

end ShiftBatch.Wheel
