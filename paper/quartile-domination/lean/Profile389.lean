import Charges389

/-! Enumeration of row profiles with up to 23 selected neighbour positions.
The extra position of an inside row represents the centre itself. -/
open Finset
namespace WoW389.Pri.Arith
noncomputable section

def B0 (k : ℕ) := digit 11 757390000010927500000158798000002335960000034755700000522075000007934130000122526400001911575000030317260000488536100008039317000133083410002263046400039318104000690326900012744603600243383260004831835680103925630602623170330050464205501000000000010000000000 (min k 23)
def B1 (k : ℕ) := digit 11 485650000006972400000099816000001449860000021428600000317152000004728100000071656100001093842000017040450000266571300004281756000069307110001153912700019355726000331224010005852845400104880284001958036930038465591100790158557017487802200367742685703677426857 (min k 23)
def B (i k : ℕ) := if i=0 then B0 k else B1 k
def due (i k : ℕ) : ℝ := (B i k:ℝ) / S

def load (u n p t : ℕ) :=
  let l := if u = 1 then 0 else u
  let s := 2*n + 3*p + 4*t
  l * price rates 1 s (l-1) +
  n * price rates 1 (s-2) l +
  p * price rates 2 (s-3) l +
  t * price rates 3 (s-4) l

def fits (i k u n p t : ℕ) := decide (load u n p t ≤ M * B i k)

def pattern (i k p t : ℕ) :=
  let r := k+i-3*t-2*p
  if i=0 then fits 0 k r 0 p t else
    fits 1 k 0 r p t && (r == 0 || fits 1 k (r-1) 1 p t)

def levels (i k : ℕ) :=
  allBelow (fun t => allBelow (fun p => pattern i k p t)
    ((k+i-3*t)/2+1)) ((k+i)/3+1)

set_option maxRecDepth 4000
set_option maxHeartbeats 30000000

theorem outside : allBelow (fun j => levels 0 (j+3)) 21 = true := by decide +kernel
theorem inside : allBelow (fun j => levels 1 (j+2)) 22 = true := by decide +kernel

theorem fit_bound {i k u n p t : ℕ} (hk : 3 ≤ k+i) (hu : k ≤ 23)
    (he : u+n+2*p+3*t = k+i)
    (hx : (i=0 ∧ n=0) ∨ (i=1 ∧ (u=0 ∨ n=1))) :
    load u n p t ≤ M * B i k := by
  have h : levels i k = true := by
    rcases hx with ⟨rfl,_⟩|⟨rfl,_⟩
    · convert all_ok outside (k-3) (by omega) using 2
      rw [Nat.sub_add_cancel (by omega)]
    · convert all_ok inside (k-2) (by omega) using 2
      rw [Nat.sub_add_cancel (by omega)]
  rw [levels] at h
  have hz := all_ok (all_ok h t (by omega)) p (by omega)
  rw [pattern] at hz
  rcases hx with ⟨rfl,rfl⟩|⟨rfl,hx⟩
  · rw [ite_eq_left rfl,show k+0-3*t-2*p = u by omega,fits,decide_eq_true_eq] at hz
    exact hz
  · rw [ite_eq_right (by decide : (1:ℕ) ≠ 0),Bool.and_eq_true] at hz
    rcases hx with rfl | rfl
    · rw [show k+1-3*t-2*p = n by omega] at hz
      exact of_decide_eq_true hz.1
    · rw [Bool.or_eq_true,beq_iff_eq] at hz
      have hu' := hz.2.resolve_left (by omega)
      rw [show k+1-3*t-2*p-1 = u by omega,fits,decide_eq_true_eq] at hu'
      exact hu'

theorem anti : allBelow (fun i => allBelow (fun j => decide (B i (j+1) ≤ B i j)) 23) 2 = true := by
  decide +kernel

theorem due_mono {i : ℕ} (hi : i ≤ 1) : Antitone (due i) := by
  apply antitone_nat_of_succ_le
  intro j
  apply div_le_div_of_nonneg_right _ Spos.le
  apply Nat.cast_le.mpr
  by_cases h : j < 23
  · exact of_decide_eq_true (all_ok (all_ok anti i (by omega)) j h)
  · simp [B,B0,B1,min_eq_right (le_of_not_gt h),min_eq_right (show 23 ≤ j+1 by omega)]

theorem due_nn (i k : ℕ) : 0 ≤ due i k := by unfold due; positivity
theorem due_clip (i k : ℕ) : due i (min k 23) = due i k := by simp [due,B,B0,B1]

#print axioms fit_bound
#print axioms due_mono
end
end WoW389.Pri.Arith
