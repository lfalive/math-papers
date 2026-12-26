import Schedule389
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Log concavity of the gain when the residual row can be satisfied. -/
open Real Set
namespace WoW389.Pri
noncomputable section

theorem tail_log {g f r : ℝ → ℝ}
    (gc : Continuous g) (fc : Continuous f)
    (g1 : g 1 = 0) (f1 : 0 ≤ f 1)
    (fp : ∀ x ∈ Ioo (0:ℝ) 1, 0 < f x)
    (hgd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt g (-f x) x)
    (hfd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (f x * r x) x)
    (hra : AntitoneOn r (Ioo 0 1)) :
    (∀ x ∈ Ico (0:ℝ) 1, 0 < g x) ∧ ConcaveOn ℝ (Ico 0 1) (fun x => log (g x)) := by
  have hanti : StrictAntiOn g (Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 1) gc.continuousOn
    rw [interior_Icc]
    intro x hx
    rw [(hgd x hx).deriv]
    exact neg_lt_zero.mpr (fp x hx)
  have gp : ∀ x ∈ Ico (0:ℝ) 1, 0 < g x := by
    intro x hx
    rw [← g1]
    exact hanti ⟨hx.1,hx.2.le⟩ ⟨zero_le_one,le_rfl⟩ hx.2
  have plus : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ f x + r x * g x := by
    intro x hx
    have h : AntitoneOn (fun y => f y + r x * g y) (Icc x 1) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun y => f y * r y + r x * (-f y))
        (convex_Icc _ _) (fc.add (continuous_const.mul gc)).continuousOn
      · rw [interior_Icc]
        intro y hy
        have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hx.1.trans hy.1,hy.2⟩
        exact ((hfd y hy').add ((hgd y hy').const_mul (r x))).hasDerivWithinAt
      · rw [interior_Icc]
        intro y hy
        have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hx.1.trans hy.1,hy.2⟩
        linarith only [mul_le_mul_of_nonneg_left (hra hx hy' hy.1.le) (fp y hy').le]
    have q := h (left_mem_Icc.mpr hx.2.le) (right_mem_Icc.mpr hx.2.le) hx.2.le
    simpa only [g1,mul_zero,add_zero] using le_trans
      (show 0 ≤ f 1 + r x * g 1 by simpa [g1]) q
  have hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun y => log (g y)) (-f x / g x) x :=
    fun x hx => (hgd x hx).log (gp x ⟨hx.1.le,hx.2⟩).ne'
  have hm : MonotoneOn (f / g) (Ioo 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun x => (f x * r x * g x - f x * (-f x)) / g x ^ 2)
      (convex_Ioo _ _) (fc.continuousOn.div gc.continuousOn
        (fun x hx => (gp x ⟨hx.1.le,hx.2⟩).ne'))
    · rw [interior_Ioo]
      intro x hx
      exact ((hfd x hx).div (hgd x hx) (gp x ⟨hx.1.le,hx.2⟩).ne').hasDerivWithinAt
    · rw [interior_Ioo]
      intro x hx
      exact div_nonneg (by linarith only [mul_nonneg (fp x hx).le (plus x hx)]) (sq_nonneg _)
  refine ⟨gp,AntitoneOn.concaveOn_of_deriv (convex_Ico _ _)
    (gc.continuousOn.log fun x hx => (gp x hx).ne') ?_ ?_⟩
  · rw [interior_Ico]
    exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ico]
    intro x hx y hy h
    rw [(hd y hy).deriv,(hd x hx).deriv,neg_div,neg_div]
    exact neg_le_neg (hm hx hy h)

def wave (n : ℕ) (b x : ℝ) := 1 - x^(n+1) * (1+b-b*x^2)

theorem wave_log (n : ℕ) (b : ℝ) (hb : 0 ≤ b) (hu : 2*b ≤ n+1) :
    (∀ x ∈ Ico (0:ℝ) 1, 0 < wave n b x) ∧
      ConcaveOn ℝ (Ico 0 1) (fun x => log (wave n b x)) := by
  let P := ((n:ℝ)+1)*(1+b)
  let Q := ((n:ℝ)+3)*b
  let A := fun x : ℝ => P-Q*x^2
  have pp : 0 < P := by unfold P; positivity
  have pq : Q ≤ P := by unfold P Q; linarith
  have qp : 0 ≤ Q := by unfold Q; positivity
  have ap : ∀ x ∈ Ioo (0:ℝ) 1, 0 < A x := by
    intro x hx
    exact sub_pos.mpr (lt_of_le_of_lt (mul_le_mul_of_nonneg_right pq (sq_nonneg _))
      (mul_lt_of_lt_one_right pp (pow_lt_one₀ hx.1.le hx.2 (by decide))))
  let f := fun x : ℝ => x^n * A x
  let r := fun x : ℝ => (n:ℝ)/x - (2*Q*x)/A x
  refine tail_log (f := f) (r := r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold wave; fun_prop
  · unfold f A; fun_prop
  · simp [wave]
  · simpa [f,A] using pq
  · exact fun x hx => mul_pos (pow_pos hx.1 _) (ap x hx)
  · intro x _
    have hd := (((hasDerivAt_pow (n+1) x).mul
      (((hasDerivAt_pow 2 x).const_mul b).const_sub (1+b)))).const_sub 1
    change HasDerivAt (wave n b) _ _ at hd
    convert hd using 1
    unfold f A P Q
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.add_sub_cancel,pow_succ]
    ring
  · intro x hx
    have hd := (hasDerivAt_pow n x).mul (((hasDerivAt_pow 2 x).const_mul Q).const_sub P)
    have a := (ap x hx).ne'
    have h := hx.1.ne'
    change HasDerivAt f _ _ at hd
    change HasDerivAt f (↑n * x ^ (n-1) * A x + x ^ n * -(Q * (↑(2:ℕ) * x ^ (2-1)))) x at hd
    convert hd using 1
    have e : (n:ℝ) * x^(n-1) * x = n * x^n := by
      cases n with
      | zero => simp
      | succ n => rw [mul_assoc,← pow_succ,Nat.succ_sub_one]
    unfold f r
    norm_num
    field_simp
    linarith only [congrArg (fun y => y * A x) e]
  · intro x hx y hy h
    have ha : A y ≤ A x := sub_le_sub_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le h _) qp) _
    exact sub_le_sub (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hx.1 h)
      (div_le_div₀ (mul_nonneg (by positivity) hy.1.le) (mul_le_mul_of_nonneg_left h
        (by positivity : 0 ≤ 2*Q)) (ap y hy) ha)

theorem gain_good (s l : ℕ) (h : 0 < s ∨ 2 ≤ l) :
    (∀ x ∈ Ico (0:ℝ) 1, 0 < gain s l x) ∧
      ConcaveOn ℝ (Ico 0 1) (fun x => log (gain s l x)) := by
  let b := l-1
  let n := s + 2*b - 1
  have ha : n+1 = s + 2*b := by unfold n b; omega
  have he : gain s l = wave n b := by
    funext x
    unfold gain two wave
    rw [ha,pow_add,pow_mul x 2 b]
    unfold b
    cases l with
    | zero => simp
    | succ l =>
      simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ (x^2) l]
      ring
  rw [he]
  exact wave_log _ _ (Nat.cast_nonneg _) (by exact_mod_cast (show 2*b ≤ n+1 by omega))

#print axioms gain_good
end
end WoW389.Pri
