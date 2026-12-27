import TruncatedPowers
noncomputable section
namespace OddCells

/-- The order-q derivatives of the degree-seven approximation to 1/(k+x). -/
def jet (k q : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 8, (2 * (2*(k:ℝ)+1)^(7-i) *
    ((-2:ℝ)^q * (i.descFactorial q:ℝ))) * (1-2*x)^(i-q)

theorem jet_deriv (k q : ℕ) (x : ℝ) :
    HasDerivAt (jet k q) (jet k (q+1) x) x := by
  unfold jet
  apply HasDerivAt.fun_sum
  intro i _
  have hd : HasDerivAt (fun t : ℝ => 1-2*t) (-2) x := by
    simpa using ((hasDerivAt_id' x).const_mul 2).const_sub 1
  have hc := (hd.pow (i-q)).const_mul
    (2*(2*(k:ℝ)+1)^(7-i)*((-2:ℝ)^q*(i.descFactorial q:ℝ)))
  simp only [Pi.pow_apply] at hc
  convert hc using 1
  simp only [Nat.descFactorial_succ,Nat.cast_mul,Nat.sub_sub,pow_succ]
  ring

theorem jet_cont (k q : ℕ) : Continuous (jet k q) :=
  continuous_iff_continuousAt.mpr fun x => (jet_deriv k q x).continuousAt

theorem jet_stop (k : ℕ) : jet k 8 = fun _ => 0 := by
  ext x
  unfold jet
  apply Finset.sum_eq_zero
  intro i hi
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
  simp

theorem jet_formula (k q : ℕ) (x : ℝ) :
    jet k q x = 2*(-2:ℝ)^q * q.factorial *
      ∑ i ∈ Finset.range 8,
        (i.choose q:ℝ) * (1-2*x)^(i-q) * (2*k+1)^(7-i) := by
  unfold jet
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  ring

theorem jet_identity (k : ℕ) (x : ℝ) :
    ((k:ℝ)+x) * jet k 0 x = (2*k+1:ℝ)^8 - (1-2*x)^8 := by
  simp [jet,Finset.sum_range_succ]
  ring

theorem jet_encloses {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    jet k 0 x / (2*k+1:ℝ)^8 ≤ 1/((k:ℝ)+x) ∧
    1/((k:ℝ)+x) ≤ jet k 0 x / ((2*k+1:ℝ)^8-1) := by
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have ha : 0 < (k:ℝ)+x := by linarith
  have h1 : 1 < (2*k+1:ℝ)^8 := one_lt_pow₀ (by linarith) (by decide)
  have h2 : (1-2*x)^8 ≤ (1:ℝ) := by
    have h : |1-2*x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hh := pow_le_pow_left₀ (abs_nonneg _) h 8
    rw [Even.pow_abs (by decide : Even 8),one_pow] at hh
    exact hh
  have h0 : (0:ℝ) ≤ (1-2*x)^8 := by positivity
  rw [div_le_div_iff₀ (by linarith) ha, div_le_div_iff₀ ha (by linarith)]
  constructor <;> linarith [jet_identity k x]

theorem jet_taylor (k : ℕ) (s y : ℝ) :
    (∑ q ∈ Finset.range 8,
      jet k q s * ((y-s)^q/(q.factorial:ℝ))) = jet k 0 y := by
  norm_num [jet, Finset.sum_range_succ, Nat.descFactorial_succ, Nat.factorial]
  ring

end OddCells
