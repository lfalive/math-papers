import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Integer multiplicities for finite distributions on positions. -/
namespace DigitWindow
open Finset

def mass (xs : List ℕ) (f : ℕ → ℕ) := (xs.map f).sum
def join (xs ys : List ℕ) := xs.flatMap fun i => ys.map (i + ·)
def box (n : ℕ) (f : ℕ → ℕ) (x : ℕ) := ∑ i ∈ range n, f (x+i)
def row (n : ℕ) := List.range n
def copies (m : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | k+1 => join (copies m k) (row m)

variable (a b : List ℕ) (f g : ℕ → ℕ) (n m x : ℕ)

@[simp] theorem mass_cons : mass (x :: a) f = f x + mass a f := by simp [mass]
@[simp] theorem mass_append : mass (a ++ b) f = mass a f + mass b f := by simp [mass]
@[simp] theorem mass_one : mass a (fun _ => 1) = a.length := by
  induction a <;> simp_all [mass, Nat.add_comm]
theorem mass_add : mass a (fun x => f x + g x) = mass a f + mass a g := by
  induction a <;> simp_all [mass]; omega
theorem mass_mono (h : ∀ i, f i ≤ g i) : mass a f ≤ mass a g := by
  induction a with
  | nil => simp [mass]
  | cons x a ih => simpa only [mass_cons] using Nat.add_le_add (h x) ih
theorem mass_const : mass a (fun _ => n) = a.length * n := by
  induction a <;> simp_all [mass, Nat.succ_mul, Nat.add_comm]
theorem mass_map (u : ℕ → ℕ) :
    mass (a.map u) f = mass a (fun x => f (u x)) := by simp [mass,Function.comp_def]
theorem mass_join :
    mass (join a b) f = mass a (fun i => mass b (fun j => f (i+j))) := by
  induction a with
  | nil => simp [join,mass]
  | cons i a ih =>
    change mass (b.map (i + ·) ++ join a b) f = _
    rw [mass_append,ih,mass_cons,mass_map]
theorem mass_swap :
    mass a (fun i => mass b (fun j => f (i+j))) =
    mass b (fun j => mass a (fun i => f (j+i))) := by
  induction a with
  | nil =>
    simp [mass]
  | cons i a ih =>
    simp only [mass_cons,ih,mass_add]
    simp [Nat.add_comm]

theorem mass_row : mass (row n) (fun i => f (x+i)) = box n f x := by
  induction n with
  | zero => simp [mass,row,box]
  | succ n ih =>
    unfold row at *
    rw [List.range_succ,mass_append,ih]
    simp [mass,box,Finset.sum_range_succ]

theorem mass_boxes : mass (join a (row n)) f = mass a (box n f) := by
  simp only [mass_join,mass_row]

theorem pair_len : (join a b).length = a.length * b.length := by
  rw [← mass_one,mass_join]
  simp only [mass_one,mass_const]
theorem copies_len (k : ℕ) : (copies m k).length = m^k := by
  induction k <;> simp_all [copies,pair_len,row,pow_succ]

theorem box_comm :
    box m (box n f) x = box n (box m f) x := by
  simp only [box]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [Nat.add_right_comm]

#print axioms mass_boxes
#print axioms copies_len
#print axioms box_comm
end DigitWindow
