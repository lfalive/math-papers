import Cap389

/-! For d ≥ 63 the unadjusted per-degree factor is nondecreasing.
This permits a finite certificate even for arbitrary vertex counts. -/
open Finset
namespace WoW389.Grid
noncomputable section

theorem tangent_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    x ^ n * (y + n * (y-x)) ≤ y ^ (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : x * (y + ((n:ℝ)+1) * (y-x)) ≤ y * (y + (n:ℝ) * (y-x)) := by
      nlinarith only [mul_nonneg (show (0:ℝ) ≤ n by positivity) (sq_nonneg (y-x))]
    rw [Nat.cast_succ,pow_succ x,pow_succ y]
    linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg hx n),mul_le_mul_of_nonneg_right ih hy]

theorem self_step {t d : ℕ} (ht : t ≤ 700) (hd : 3 ≤ d) :
    selfProb t d ≤ selfProb t (d+1) := by
  have hz := rate_mem ht
  have h : rate t ^ d ≤ ltTwo t d := le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hz.2)) (pow_nonneg hz.1 _))
  rw [selfProb,ite_eq_left hd,selfProb,ite_eq_left (by omega : 3 ≤ d+1),ltTwo_step]
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hz.2)]

theorem near_step {t d : ℕ} (ht : t ≤ 630) (hd : 63 ≤ d) :
    nearProb t d ^ d ≤ nearProb t (d+1) ^ (d+1) := by
  have hu : t ≤ 700 := by omega
  obtain ⟨hz,hz'⟩ := rate_mem hu
  have h0 : rate t ≤ 9/10 := by
    have he : (t:ℝ) ≤ 630 := by exact_mod_cast ht
    unfold rate
    linarith
  have hm : (63:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 ≤ 1-rate t := sub_nonneg.mpr hz'
  have h1 : 2 ≤ (d:ℝ) - (d+1) * rate t := by
    nlinarith only [hm,mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ d+1 by positivity)]
  have h2 : (d+1:ℝ) * ((1-rate t) * rate t^(d-1)) ≤ 2*ltTwo t (d-1) := by
    have hpow : rate t^(d-1) ≤ rate t^(d-1-1) :=
      pow_le_pow_of_le_one hz hz' (by omega)
    have hge : (d:ℝ)+1 ≤ 2*((d-1:ℕ):ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
      linarith
    have h3 := mul_le_mul hge hpow (pow_nonneg hz _) (by positivity)
    unfold ltTwo
    linarith only [mul_le_mul_of_nonneg_right h3 hp,pow_nonneg hz (d-1)]
  have h4 : ((d:ℝ)+1) * ltTwo t d ≤ d * ltTwo t (d-1) := by
    have he := ltTwo_step t (d-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at he
    rw [he]
    linarith only [h2,mul_le_mul_of_nonneg_right h1 (two_mem hu (d-1)).1]
  have h5 : 1 ≤ nearProb t (d+1) + d*(nearProb t (d+1)-nearProb t d) := by
    simp only [nearProb,show 3 ≤ d by omega,show 3 ≤ d+1 by omega,
      ↓reduceIte,Nat.add_sub_cancel]
    linarith only [mul_le_mul_of_nonneg_left h4 hz]
  have h6 := near_mem hu d
  exact (le_mul_of_one_le_right (pow_nonneg h6.1 d) h5).trans
    (tangent_pow h6.1 (near_mem hu (d+1)).1 d)

def raw (t d : ℕ) := selfProb t d * nearProb t d ^ d

theorem raw_tail {t : ℕ} (ht : t ≤ 630) {d : ℕ} (hd : 63 ≤ d) :
    raw t 63 ≤ raw t d := by
  have hu : t ≤ 700 := by omega
  induction d,hd using Nat.le_induction with
  | base => exact le_rfl
  | succ d hd ih =>
    exact ih.trans (mul_le_mul (self_step hu (by omega : 3 ≤ d))
      (near_step ht hd) (pow_nonneg (near_mem hu d).1 d) (self_mem hu (d+1)).1)

def plain (t d : ℕ) : Lens := ⟨0,128,1,nearProb t d⟩

set_option maxRecDepth 4096 in
theorem raw_legal {t : ℕ} (ht : t ≤ 630) {a : ℝ} {d : ℕ} (hd : 63 ≤ d)
    (h : 0 < raw t 63) : Legal t d a (plain t d) ∧ 0 < selfProb t d := by
  have hu : t ≤ 700 := by omega
  have h1 : 0 < selfProb t d * nearProb t d ^ d := h.trans_le (raw_tail ht hd)
  have h2 := pos_of_mul_pos_left h1 (pow_nonneg (near_mem hu _).1 _)
  have h3 := pos_of_mul_pos_right h1 h2.le
  have h4 : 0 < nearProb t d := by
    refine lt_of_le_of_ne (near_mem hu d).1 ?_
    intro e
    rw [← e,zero_pow (by omega : d ≠ 0)] at h3
    exact (lt_irrefl _ h3)
  refine ⟨⟨⟨le_rfl,(credit_mem d).1,?_⟩,by norm_num [plain],by norm_num [plain],by norm_num [plain],h4,
    ?_,le_rfl,?_⟩,h2⟩
  · simp only [plain,zero_mul]
    exact sub_nonneg.mpr (two_mem hu _).2
  · simp [plain,boosted]
  · norm_num [plain,coefficient]

#print axioms raw_tail
#print axioms raw_legal
end
end WoW389.Grid
