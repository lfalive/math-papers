import Keep389

open Finset
namespace WoW389
noncomputable section

/-- The score of a vertex of cross degree t is 147 minus this penalty. -/
def loss (t : ℕ) : ℕ :=
  if t ≤ 2 then 621 else if t = 3 then 387 else if t = 4 then 330 else
  if t = 5 then 96 else if t = 6 then 70 else if t = 7 then 50 else
  if t = 8 then 30 else if t = 9 then 15 else 0

def tax (t : ℕ) : ℕ :=
  if t = 2 then 534 else if t = 3 then 351 else if t = 4 then 324 else 120

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem price_table :
    ∀ t : Fin 11, ∀ j k : Fin 4,
      2 ≤ t.val →
      (147 + tax t.val)*(3^j.val*2^k.val) ≤
        (loss t.val + 117*j.val + 81*k.val)*(3^j.val*2^k.val) +
          60*(t.val - j.val - k.val - 1) := by
  decide +kernel

theorem high_tax {t : ℕ} (h : 10 ≤ t) : tax t = 120 := by
  simp [tax,show t ≠ 2 by omega,show t ≠ 3 by omega,show t ≠ 4 by omega]

theorem high_loss {t : ℕ} (h : 10 ≤ t) : loss t = 0 := by
  simp [loss,show ¬ t ≤ 2 by omega,show t ≠ 3 by omega,show t ≠ 4 by omega,
    show t ≠ 5 by omega,show t ≠ 6 by omega,show t ≠ 7 by omega,
    show t ≠ 8 by omega,show t ≠ 9 by omega]

theorem price (t i j k : ℕ) (ht : 2 ≤ t) :
    (147:ℝ) + tax t ≤ (loss t:ℝ) + 267*i + 117*j + 81*k +
      60*((t-i-j-k-1:ℕ):ℝ)*((0:ℝ)^i*(1/3)^j*(1/2)^k) := by
  have base : 147 + tax t ≤ loss t + 267 := by
    have hh : ∀ i : Fin 10, 147 + tax i.val ≤ loss i.val + 267 := by decide +kernel
    by_cases h : 10 ≤ t
    · rw [high_tax h,high_loss h]
    · exact hh ⟨t,by omega⟩
  by_cases h : 267 ≤ 267*i+117*j+81*k
  · have he : (147:ℝ) + tax t ≤ (loss t:ℝ) + 267*i + 117*j + 81*k := by
      exact_mod_cast (show 147 + tax t ≤ loss t + 267*i + 117*j + 81*k by omega)
    exact he.trans (le_add_of_nonneg_right (by positivity))
  have hi : i = 0 := by omega
  subst i
  simp only [Nat.sub_zero,pow_zero,one_mul,Nat.cast_zero,mul_zero,add_zero]
  have he := price_table ⟨min t 10,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩
    (show 2 ≤ min t 10 by omega)
  simp only at he
  have h1 : tax (min t 10) = tax t := by
    rcases le_total t 10 with hj|hj
    · rw [min_eq_left hj]
    · rw [min_eq_right hj]
      rw [high_tax hj]; decide
  have h2 : loss (min t 10) = loss t := by
    rcases le_total t 10 with hj|hj
    · rw [min_eq_left hj]
    · rw [min_eq_right hj]
      rw [high_loss hj]; decide
  rw [h1,h2] at he
  have hh : (147 + tax t)*(3^j*2^k) ≤
      (loss t + 117*j + 81*k)*(3^j*2^k) + 60*(t-j-k-1) := by omega
  have hr : ((147:ℝ) + tax t)*(3^j*2^k) ≤
      ((loss t:ℝ) + 117*j + 81*k)*(3^j*2^k) + 60*((t-j-k-1:ℕ):ℝ) := by exact_mod_cast hh
  rw [div_pow,div_pow,one_pow,one_pow,div_mul_div_comm,← mul_div_assoc,mul_one]
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity : (0:ℝ)<3^j*2^k)]
  linarith

theorem loss_diff (t d : ℕ) (ht : 2 ≤ t) (hle : t ≤ d) :
    loss t ≤ loss d + 234*(d-t) := by
  have h1 : ∀ n : ℕ, 2 ≤ n → loss n ≤ loss (n+1) + 234 := by
    intro n _
    have hh : ∀ i : Fin 10, loss i.val ≤ loss (i.val+1) + 234 := by decide +kernel
    by_cases h : 10 ≤ n
    · rw [high_loss h]; omega
    · exact hh ⟨n,by omega⟩
  induction d,hle using Nat.le_induction with
  | base => simp
  | succ d h ih => have := h1 d (ht.trans h); omega
end
end WoW389
#print axioms WoW389.price
