import Entry389

/-! Integer binomial sums and a common denominator for rational probabilities. -/
open Finset
namespace WoW389.Lottery
noncomputable section
open Pri.Arith

def P : ℕ := 1000000
def prob (z : ℕ) : ℝ := z / P
theorem Ppos : 0 < (P:ℝ) := by norm_num [P]
theorem prob_ok {z : ℕ} (hz : z ≤ P) : 0 ≤ prob z ∧ prob z ≤ 1 :=
  ⟨by unfold prob; positivity,(div_le_one Ppos).mpr (Nat.cast_le.mpr hz)⟩

def choose (n k : ℕ) :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0
theorem choose_ok (n k : ℕ) : choose n k = n.choose k := by
  unfold choose
  split
  next h => exact (Nat.choose_eq_factorial_div_factorial h).symm
  next h => exact (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)).symm

def comb (z d : ℕ) (f : ℕ → ℕ) :=
  acc (fun k => choose d k * z^k * (P-z)^(d-k) * f k) (d+1)

theorem comb_ok {z : ℕ} (hz : z ≤ P) (d : ℕ) (f : ℕ → ℕ) {a : ℝ} {g : ℕ → ℝ}
    (hf : ∀ k, (f k:ℝ) = a * g k) :
    (comb z d f:ℝ) = P^d * a * bin (prob z) d g := by
  rw [comb,acc_eq,Nat.cast_sum,bin,mul_sum]
  apply sum_congr rfl
  intro k hk
  have hy := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [Nat.cast_mul,hf,choose_ok]
  rw [pmf,prob,show (1:ℝ)-(z:ℝ)/P = ((P:ℝ)-z)/P by have := Ppos; field_simp]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub hz,div_pow,div_pow,
    show (P:ℝ)^d = P^(d-k) * (P:ℝ)^k by rw [← pow_add,Nat.sub_add_cancel hy]]
  have := Ppos
  field_simp

def blend (z k : ℕ) := (P-z)*B 0 k + z*B 1 k
def initial : ℕ := 6322573143

theorem init_eq : (initial:ℝ) = S*alpha := by norm_num [initial,alpha,I,S]

theorem blend_ok {z : ℕ} (hz : z ≤ P) (k : ℕ) :
    (blend z k:ℝ) = (P:ℝ)*S*mix (prob z) k := by
  have := Ppos
  have := Spos
  rw [blend,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hz,mix,prob,due,due]
  field_simp

def raw (z d : ℕ) := z * initial * P^d + comb z d (blend z)
def deno (d : ℕ) := P^(d+1)*S
theorem deno_pos (d : ℕ) : 0 < (deno d:ℝ) := by unfold deno P S; positivity

theorem raw_ok {z : ℕ} (hz : z ≤ P) (d : ℕ) :
    (raw z d:ℝ) = deno d * value (prob z) d := by
  rw [raw,Nat.cast_add,comb_ok hz _ _ (blend_ok hz),value,deno,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,init_eq,Nat.cast_mul,Nat.cast_pow,pow_succ]
  have := Ppos
  unfold prob
  field_simp

def up (z d f : ℕ) := (raw z d * f + deno d - 1) / deno d

theorem up_ok {z : ℕ} (hz : z ≤ P) (d f : ℕ) :
    f * value (prob z) d ≤ (up z d f:ℝ) := by
  have hn : 0 < deno d := by exact_mod_cast deno_pos d
  have h : raw z d * f ≤ up z d f * deno d := by
    have he := Nat.mod_add_div (raw z d * f + deno d - 1) (deno d)
    have h' := Nat.mod_lt (raw z d * f + deno d - 1) hn
    rw [up,mul_comm _ (deno d)]
    omega
  have hl := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_mul,Nat.cast_mul,raw_ok hz] at hl
  exact le_of_mul_le_mul_left (by linarith only [hl]) (deno_pos d)

#print axioms raw_ok
#print axioms up_ok
end
end WoW389.Lottery
