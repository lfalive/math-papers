import BorrowTree
namespace BitProbe
open BitProbe.Tree

/-- Weighted mass of leaves as a function of their depth. -/
noncomputable def avg (f : ℕ → ℝ) : Tree → ℕ → ℝ
  | leaf, d => f d
  | branchBit a b, d => (avg f a (d+1)+avg f b (d+1))/2

theorem exponential (t : Tree) (d : ℕ) :
    avg (fun j => (3/2:ℝ)^j) t d = (3/2:ℝ)^d * moment t := by
  induction t generalizing d with
  | leaf => simp [avg,moment]
  | branchBit a b ha hb =>
    rw [avg,ha,hb,moment,pow_succ]
    ring

def tail (r d : ℕ) : ℝ := if r ≤ d then 1 else 0

theorem truncated (t : Tree) (d r : ℕ) :
    (3/2:ℝ)^r * avg (tail r) t d ≤ avg (fun j => (3/2:ℝ)^j) t d := by
  induction t generalizing d with
  | leaf =>
    rw [avg,avg,tail]
    split
    · rename_i h
      rw [mul_one]
      exact pow_le_pow_right₀ (by norm_num) h
    · rw [mul_zero]
      positivity
  | branchBit a b ha hb =>
    rw [avg,avg]
    linarith [ha (d+1),hb (d+1)]

theorem tailBound (r n : ℕ) (t : Tree) (h : Fits n t) :
    (3/2:ℝ)^r * avg (tail r) t 0 ≤ (5:ℝ)^n := by
  have h1 := truncated t 0 r
  rw [exponential, pow_zero,one_mul] at h1
  exact h1.trans (budget h)

/-- Only the mass of the successful leaves of depth below the cutoff is needed. -/
theorem transfer {r n : ℕ} {t : Tree} (h : Fits n t)
    (mass produced scale : ℝ) (hs : 0 ≤ scale)
    (hr : 2*(5:ℝ)^n ≤ (3/2:ℝ)^r * mass)
    (hg : scale*(mass-avg (tail r) t 0) ≤ produced) :
    scale*mass/2 ≤ produced := by
  have hb : 2 * avg (tail r) t 0 ≤ mass := by
    apply le_of_mul_le_mul_left _ (show 0 < (3/2:ℝ)^r by positivity)
    linarith [tailBound r n t h]
  have hc := mul_le_mul_of_nonneg_left hb hs
  linarith
end BitProbe
#print axioms BitProbe.exponential
#print axioms BitProbe.truncated
#print axioms BitProbe.tailBound
#print axioms BitProbe.transfer
