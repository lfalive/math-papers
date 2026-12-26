import Star389
import BinRaw389

/-! Integer numerators for the independent and star-coupled row means. -/
open Finset
namespace WoW389.Lottery
noncomputable section
open Pri.Arith

def a : ℕ := 277729
def y : ℕ := 54000
def excess (k : ℕ) := B 0 k - B 1 k

def smooth : ℕ → ℕ → ℕ
| 0,k => excess k
| j+1,k => (P-y)*smooth j k + y*smooth j (k+1)

def full (d : ℕ) := S*P^d
def outer (d : ℕ) := comb a d (B 0)
def starNum (d j : ℕ) := comb a (d-j) (smooth j)

theorem full_pos (d : ℕ) : 0 < (full d:ℝ) := by unfold full S P; positivity
theorem p_cast : p = prob a := by norm_num [p,prob,a,P]
theorem attenuation : p*rho = prob y := by norm_num [p,rho,Q,prob,y,P]

theorem excess_cast (k : ℕ) : (excess k:ℝ) = S*diff k := by
  have h := diff_nn k
  have := Spos
  rw [diff,due,due,sub_nonneg,div_le_div_iff_of_pos_right Spos,Nat.cast_le] at h
  rw [excess,Nat.cast_sub h,diff,due,due]
  field_simp

theorem iter_times (z : ℝ) (j : ℕ) (f : ℕ → ℝ) :
    iterate z (j+1) f = times z (iterate z j f) := by
  induction j generalizing f with
  | zero => simp [iterate]
  | succ j ih => exact ih (times z f)

theorem smooth_cast (j k : ℕ) : (smooth j k:ℝ) = (S:ℝ)*P^j*iterate (p*rho) j diff k := by
  induction j generalizing k with
  | zero => simp [smooth,excess_cast,iterate]
  | succ j ih =>
    rw [smooth,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by decide : y ≤ P),
      ih,ih,iter_times,times,pow_succ]
    rw [attenuation,prob]
    have := Ppos
    field_simp

theorem outer_cast (d : ℕ) : (outer d:ℝ) = full d * bin p d (due 0) := by
  have hs := Spos
  have he : ∀ k : ℕ, (B 0 k:ℝ) = S*due 0 k := by intro k; rw [due]; field_simp
  rw [outer,comb_ok (by decide : a ≤ P) _ _ he,← p_cast,full,Nat.cast_mul,Nat.cast_pow,mul_comm _ (S:ℝ)]

theorem star_cast {d j : ℕ} (hj : j ≤ d) :
    (starNum d j:ℝ) = full d * starMean d j := by
  rw [starNum,comb_ok (by decide : a ≤ P) _ _ (smooth_cast j),← p_cast,starMean,full,
    Nat.cast_mul,Nat.cast_pow,mul_left_comm,← pow_add,Nat.sub_add_cancel hj]

theorem gain_cast {d j : ℕ} (hj : j ≤ d) :
    (full d:ℝ)*gain d j = p*((starNum d j:ℝ) - starNum d 0) := by
  rw [gain,star_cast hj,star_cast (Nat.zero_le d)]
  simp only [starMean,iterate,Nat.sub_zero]
  ring

#print axioms gain_cast
end
end WoW389.Lottery
