import SkyRate

/-!
Arithmetic transfer from Recamán's sequence. The master identity, locality
principle and high-altitude play follow Chardine, arXiv:2612.03291, §§2–4.
We prove the estimates directly for the original recurrence.
-/

namespace RecamanSky
open Finset

def downs (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Icc 1 n).filter fun i => a i < a (i-1)).card

def bal (a : ℕ → ℕ) (n : ℕ) : ℤ := n - 2*(downs a n : ℤ)

def fresh (a : ℕ → ℕ) (n : ℕ) : Prop :=
  n+1 < a n ∧ ∀ i ≤ n, a i ≠ a n-(n+1)

open Classical in
def Rec (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ ∀ n, a (n+1) = if fresh a n then a n-(n+1) else a n+(n+1)

variable {a : ℕ → ℕ} {s t n K b C : ℕ}

@[simp] theorem bal_zero (a : ℕ → ℕ) : bal a 0 = 0 := by
  simp [bal,downs]

theorem downs_succ (a : ℕ → ℕ) (n : ℕ) :
    downs a (n+1) = if a (n+1) < a n then downs a n + 1 else downs a n := by
  have h : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext i
    simp only [mem_insert, mem_Icc]
    omega
  unfold downs
  rw [h,filter_insert, Nat.add_sub_cancel]
  split
  · exact card_insert_of_notMem (by simp)
  · rfl

theorem Rec.bal_step (P : Rec a) (n : ℕ) :
    (bal a (n+1) = bal a n - 1 ∧ fresh a n) ∨
    (bal a (n+1) = bal a n + 1 ∧ ¬fresh a n) := by
  classical
  have hs := P.2 n
  unfold bal
  rw [downs_succ]
  split at hs
  next h =>
    have := h.1
    rw [ite_eq_left (by omega)]
    exact Or.inl ⟨by omega,h⟩
  next h =>
    rw [ite_eq_right (by omega)]
    exact Or.inr ⟨by omega,h⟩

theorem Rec.walk (P : Rec a) (N : ℕ) : Walk (bal a) N := by
  intro i _
  exact (P.bal_step i).elim (fun h => Or.inr h.1) (fun h => Or.inl h.1)

theorem Rec.jump (P : Rec a) (n : ℕ) :
    (a (n+1):ℤ) - a n = (n+1:ℕ)*(bal a (n+1)-bal a n) := by
  have hs := P.2 n
  rcases P.bal_step n with ⟨hb,hf⟩|⟨hb,hf⟩
  · rw [ite_eq_left hf] at hs
    rw [hb]
    have := hf.1
    rw [show bal a n-1-bal a n = -1 by omega]
    simp only [mul_neg, mul_one]
    omega
  · rw [ite_eq_right hf] at hs
    rw [hb, show bal a n+1-bal a n = 1 by omega,mul_one]
    omega

theorem Rec.area (P : Rec a) (s k : ℕ) :
    (a (s+k) : ℤ) - a s =
      ((s+k:ℕ)+1:ℤ)*(bal a (s+k)-bal a s) -
      ∑ i ∈ range (k+1), (bal a (s+i)-bal a s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,← Nat.add_assoc]
    have hj := P.jump (s+k)
    push_cast at ih hj ⊢
    rw [Nat.add_assoc s k 1] at hj ⊢
    linarith only [ih,hj]

theorem Rec.coarse (P : Rec a) (n i : ℕ) :
    let e := (a (n+i) : ℤ) - a n - n*(bal a (n+i)-bal a n);
    -((i:ℤ)^2) ≤ e ∧ e ≤ (i:ℤ)^2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hj := P.jump (n+i)
    have hw := (P.walk (n+i+1)) (n+i) (by omega)
    simp only [← Nat.add_assoc,Nat.cast_add,Nat.cast_one] at hj ih ⊢
    rcases hw with h|h <;> rw [h] at hj ⊢ <;>
      constructor <;> linarith [show (0:ℤ) ≤ i by omega]

theorem Rec.balance (P : Rec a) (n : ℕ) :
    (n:ℤ)*bal a n = a n + ∑ i ∈ range n, bal a i := by
  have h := P.area 0 n
  rw [sum_range_succ] at h
  simp only [zero_add,bal_zero,sub_zero,P.1,Nat.cast_zero] at h
  linarith

theorem Rec.nonneg (P : Rec a) (n : ℕ) : 0 ≤ bal a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn]
    · have h : 0 ≤ ∑ i ∈ range n, bal a i := sum_nonneg
        (fun i hi => ih i (mem_range.mp hi))
      have hb := P.balance n
      by_contra! hh
      have := mul_neg_of_pos_of_neg (show (0:ℤ) < n by omega) hh
      omega

/-- A pointwise quadratic bound gives a linear bound for the sign imbalance.
The term at i=0 is zero, so the constant C need only be counted n-1 times. -/
theorem Rec.bal_bound (P : Rec a) (H : ∀ n : ℕ, (b:ℤ)*a n ≤ (n:ℤ)^2 + C) (n : ℕ) :
    (b:ℤ)*bal a n ≤ 2*n + (C:ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ n =>
      have he : (b:ℤ)*(∑ i ∈ range (n+1), bal a i) ≤
          (n:ℤ)*(n+1)+n*C := by
        rw [mul_sum,sum_range_succ']
        simp only [bal_zero,mul_zero,add_zero]
        calc
          _ ≤ ∑ i ∈ range n, (2*((i+1 : ℕ) : ℤ)+C) := by
            exact sum_le_sum fun i hi => ih _ (by rw [mem_range] at hi; omega)
          _ = _ := by
            clear ih
            induction n with
            | zero => simp
            | succ n ih =>
              rw [sum_range_succ,ih]
              push_cast
              ring
      apply le_of_mul_le_mul_left _ (show (0:ℤ) < ↑(n+1:ℕ) by omega)
      have hb := congrArg ((b:ℤ) * ·) (P.balance (n+1))
      dsimp at hb
      have hh := H (n+1)
      push_cast at hb hh ⊢
      linarith only [hb,hh,he,Nat.cast_nonneg (α := ℤ) n]

#print axioms Rec.area
#print axioms Rec.nonneg
#print axioms Rec.bal_bound

end RecamanSky
