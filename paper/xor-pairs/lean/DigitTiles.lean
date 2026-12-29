import DigitBox
namespace DigitWindow
open Finset
variable (m u q r x k : ℕ) (f : ℕ → ℕ)

def tiles := (row q).map (· * u)
def rest := (row r).map (q*u + ·)

theorem tiling :
    box (q*u) f x = mass (tiles u q) (fun j => box u f (x+j)) := by
  induction q with
  | zero => simp [box,tiles,mass,row]
  | succ q ih =>
    rw [Nat.succ_mul]
    unfold tiles row at *
    rw [List.range_succ,List.map_append,mass_append,← ih]
    simp only [box, sum_range_add, Nat.add_assoc,mass,List.map_singleton,List.sum_singleton]

theorem split_row (hm : m = q*u+r) :
    box m f x = mass (tiles u q) (fun j => box u f (x+j)) +
      mass (rest u q r) (fun j => f (x+j)) := by
  rw [← tiling,hm]
  unfold rest
  rw [mass_map]
  have hh : mass (row r) (fun i => f (x + (q*u+i))) = box r f (x+q*u) := by
    simp only [← Nat.add_assoc, mass_row]
  rw [hh]
  simp [box,sum_range_add,Nat.add_assoc]

/-- The first complete tile contributes a free uniform interval.
The exact remainder has size r^k. -/
theorem split_sum (hm : m = q*u+r) :
    ∃ a b : List ℕ, b.length = r^k ∧ ∀ g : ℕ → ℕ,
      mass (copies m k) g = mass a (box u g) + mass b g := by
  induction k with
  | zero => exact ⟨[],[0],by simp,by intro g; simp [mass,copies]⟩
  | succ k ih =>
    obtain ⟨a,b,hb,h⟩ := ih
    refine ⟨join a (row m) ++ join b (tiles u q),join b (rest u q r),?_,?_⟩
    · simp [pair_len,hb,rest,row,pow_succ]
    intro g
    rw [copies,mass_boxes,h,mass_append,mass_boxes]
    conv =>
      lhs; arg 1; arg 2
      ext i
      rw [box_comm]
    conv =>
      lhs; arg 2; arg 2
      ext i
      rw [split_row m u q r i g hm]
    rw [mass_add,← mass_join,← mass_join,Nat.add_assoc]

theorem distribute (R : ℕ) :
    ∃ d b : List ℕ, b.length = R*(m%u)^k ∧
      ∀ g : ℕ → ℕ, mass (join (copies m k) (row R)) g =
        mass (join d (row R)) (box u g) + mass b g := by
  have h : m = m/u*u + m%u := by
    rw [Nat.mul_comm, Nat.add_comm,Nat.mod_add_div]
  obtain ⟨a,b,hb,ho⟩ := split_sum m u (m/u) (m%u) k h
  refine ⟨a,join b (row R),?_,?_⟩
  · simp [pair_len,hb,row,Nat.mul_comm]
  intro g
  rw [mass_boxes,ho,mass_boxes,mass_boxes]
  congr 2
  exact funext (fun i => box_comm (m:=u) (n:=R) (f:=g) i)

#print axioms split_sum
#print axioms distribute
end DigitWindow
