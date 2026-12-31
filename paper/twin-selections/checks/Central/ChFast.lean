import ChSelect

/-! A kernel-computable form of the central coefficient, with no iteration
over the length of a chain. -/
open Finset
namespace ChainCount

def loop (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => loop f n + f n

theorem loop_sum (f : ℕ → ℤ) (n : ℕ) : loop f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [loop]
  | succ n ih => rw [loop, ih, sum_range_succ]

def bin (n k : ℕ) := n.descFactorial k / k.factorial

theorem bin_eq (n k : ℕ) : bin n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

def fast (L : ℕ) : ℕ → ℤ
  | 0 => peak 0 L
  | n+1 =>
    let r := ((n:ℤ)+1)*((L:ℤ)-1)/2
    loop (fun i =>
      let x := r - i * (L:ℤ)
      if x < 0 then 0 else
        (-1:ℤ)^i * (bin (n+1) i:ℤ) * (bin (x.toNat+n) n:ℤ)) (n+2)

theorem fast_eq (L n : ℕ) : fast L n = peak n L := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [fast,peak,strip,box_step]
    simp only [loop_sum,box,cone,bin_eq,Nat.cast_add,Nat.cast_one,mul_ite,mul_zero]

def evalCost (n L : ℕ) (narrow : Bool) : ℤ :=
  loop (fun j => if live j then (bin n j:ℤ) *
    ((L:ℤ)^(n-j) * (fast (2*L) j + if narrow then
      (bin j (j/2):ℤ) * fast L j else fast (2*L) j)) else 0) (n+1)

theorem eval_tight (n L : ℕ) : evalCost n L true = budget n L (tight L) := by
  simp [evalCost,loop_sum,bin_eq,fast_eq,budget,tight]

theorem eval_loose (n L : ℕ) : evalCost n L false = budget n L (loose L) := by
  simp [evalCost,loop_sum,bin_eq,fast_eq,budget,loose]

end ChainCount

#print axioms ChainCount.loop_sum
#print axioms ChainCount.bin_eq
#print axioms ChainCount.fast_eq
#print axioms ChainCount.eval_tight
#print axioms ChainCount.eval_loose
