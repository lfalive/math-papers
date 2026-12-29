import DigitTiles
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
namespace DigitWindow
open Finset

variable (a b : List ℕ) (f : ℕ → ℕ) (m k u : ℕ)

theorem box_one (x : ℕ) : box m (fun _ => 1) x = m := by simp [box]
theorem box_hit (j x : ℕ) : box m (fun i => if i = j then 1 else 0) x ≤ 1 := by
  unfold box
  by_cases h : x ≤ j
  · have ht (z : ℕ) : x+z=j ↔ z=j-x := by omega
    simp only [ht,Finset.sum_ite_eq',Finset.mem_range]
    split <;> omega
  have ht (z : ℕ) : x+z≠j := by omega
  simp [ht]

theorem mass_bound (j : ℕ) :
    m * mass (join a (row m)) (fun i => if i = j then 1 else 0) ≤
      (join a (row m)).length := by
  rw [mass_boxes,pair_len]
  have h := mass_mono a (box m (fun i => if i = j then 1 else 0))
    (fun _ => 1) (box_hit m j)
  rw [mass_one] at h
  rw [Nat.mul_comm]
  simpa [row] using Nat.mul_le_mul_right m h

theorem mem_copies (i : ℕ) (hi : i ∈ copies m k) : i ≤ k * (m-1) := by
  induction k generalizing i with
  | zero => simp [copies] at hi; omega
  | succ k ih =>
    simp only [copies,join,List.mem_flatMap,List.mem_map,row,List.mem_range] at hi
    obtain ⟨j,hj,l,hl,rfl⟩ := hi
    rw [Nat.succ_mul]
    exact Nat.add_le_add (ih j hj) (by omega)

theorem mass_zero (h : ∀ i ∈ a, f i = 0) : mass a f = 0 := by
  induction a with
  | nil => rfl
  | cons i t ih =>
    rw [mass_cons,h _ List.mem_cons_self,ih (fun j hj => h j (List.mem_cons_of_mem i hj)),Nat.add_zero]

theorem at_least (i : ℕ) (hi : i ∈ a) : f i ≤ mass a f := by
  induction a with
  | nil => simp at hi
  | cons j t ih =>
    rw [mass_cons]
    rcases List.mem_cons.mp hi with rfl | h
    · omega
    exact le_trans (ih h) (Nat.le_add_left ..)

theorem clip (w R : ℕ) (hb : k*(m-1)+(R-1)<w) (hu : 0<u)
    (heq : ∀ g, mass (join (copies m k) (row R)) g = mass a (box u g) + mass b g) :
    ∀ i ∈ a, i+u ≤ w := by
  intro i hi
  let g := fun j : ℕ => if w ≤ j then 1 else 0
  have hin (j : ℕ) (hj : j ∈ join (copies m k) (row R)) : j < w := by
    simp only [join,List.mem_flatMap,List.mem_map,row,List.mem_range] at hj
    obtain ⟨i,hi,l,hl,rfl⟩ := hj
    have := mem_copies m k i hi
    omega
  have hzero := mass_zero (join (copies m k) (row R)) g (fun j hj => ite_eq_right
    (not_le.mpr (hin j hj)))
  rw [heq] at hzero
  have h := at_least a (box u g) i hi
  by_contra! hfail
  have hlast : g (i+(u-1)) = 1 := by simp [g, show w ≤ i+(u-1) by omega]
  have hone := single_le_sum (f:=fun z => g (i+z)) (fun z _ => Nat.zero_le _)
    (mem_range.mpr (show u-1<u by omega))
  change g _ ≤ box u g i at hone
  omega

#print axioms clip
#print axioms mass_bound
end DigitWindow
