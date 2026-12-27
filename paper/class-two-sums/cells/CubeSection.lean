import CubeExpansion

/-!
Cumulative integrals and sections of products over unit cubes. Section
measure is in the first j-1 coordinates, with the final coordinate determined
by their sum. List expansion leaves the signed endpoint terms uncollected.
-/

noncomputable section
namespace OddCells

abbrev Kernel := ℕ → ℝ → ℝ

def cumulative (f : Kernel) : List ℕ → ℝ → ℝ
  | [] => T 0
  | k::ks => foldBin (f k) (cumulative f ks)

def slice (f : Kernel) : List ℕ → ℝ → ℝ
  | [] => fun _ => 0
  | [k] => fun y => if 0 < y ∧ y ≤ 1 then f k y else 0
  | k::l::ks => foldBin (f k) (slice f (l::ks))

def approx (k : ℕ) : ℝ → ℝ := jet k 0

theorem cumulative_eq (ks : List ℕ) :
    cumulative approx ks = evaluate (terms ks) 0 := by
  ext y
  induction ks generalizing y with
  | nil => simp [terms,cumulative,evaluate,unitTerm,Term.value]
  | cons k ks ih =>
    rw [cumulative,terms,funext ih]
    exact expand_integral _ _ _ (fun _ _ => Nat.zero_le _) y

theorem endpoint_sum (k : ℕ) (s y : ℝ) :
    (∑ q ∈ Finset.range 8, jet k q s * T q (y-s)) =
      if s < y then jet k 0 y else 0 := by
  by_cases h : s < y
  · simpa [T,sub_pos.mpr h,h] using jet_taylor k s y
  · simp [T,h,not_lt_of_ge (sub_nonpos.mpr (le_of_not_gt h))]

theorem slice_one (k : ℕ) (y : ℝ) :
    slice approx [k] y = evaluate (unitTerm.expand k) 1 y := by
  rw [expansion_sum,Finset.sum_sub_distrib]
  simp only [unitTerm,zero_add,Nat.add_sub_cancel,Nat.cast_zero,
    sub_zero,one_mul]
  have hz := endpoint_sum k 0 y
  simp only [sub_zero] at hz
  rw [hz, endpoint_sum k 1 y, slice]
  unfold approx
  rcases le_or_gt y 0 with h | h
  · simp [h.not_gt, show ¬(1:ℝ)<y by linarith]
  rcases le_or_gt y 1 with h' | h'
  · simp [h,h',h'.not_gt]
  · simp [h,h',h'.not_ge]

theorem slice_eq (ks : List ℕ) (h : ks ≠ []) :
    slice approx ks = evaluate (terms ks) 1 := by
  induction ks with
  | nil => contradiction
  | cons k ks ih =>
    cases ks with
    | nil =>
      ext y
      simp only [terms,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact slice_one k y
    | cons l ks =>
      rw [slice, terms, ih (List.cons_ne_nil _ _)]
      ext y
      exact expand_integral _ k 1
        (fun a ha => le_trans (by simp) (term_order (l::ks) a ha)) y

theorem term_deriv (a : Term) (h : 2 ≤ a.exponent) (y : ℝ) :
    HasDerivAt (a.value 0) (a.value 1 y) y := by
  have hd := (T_deriv (a.exponent-2) (y-a.shift)).comp y
    ((hasDerivAt_id' y).sub_const (a.shift:ℝ))
  rw [show a.exponent-2+2 = a.exponent by omega,
      show a.exponent-2+1 = a.exponent-1 by omega, mul_one] at hd
  unfold Term.value
  simpa only [Function.comp_def,Nat.sub_zero] using hd.const_mul a.coefficient

theorem eval_deriv (ts : List Term) (h : ∀ a ∈ ts, 2 ≤ a.exponent) (y : ℝ) :
    HasDerivAt (evaluate ts 0) (evaluate ts 1 y) y := by
  induction ts with
  | nil =>
    have he : evaluate [] 0 = fun _ => 0 := by ext; simp [eval_nil]
    rw [he,eval_nil]
    exact hasDerivAt_const _ _
  | cons a as ih =>
    have he : evaluate (a::as) 0 = fun x => a.value 0 x + evaluate as 0 x :=
      funext (eval_cons a as 0)
    rw [he,eval_cons]
    exact (term_deriv a (h a (by simp)) y).add (ih (fun b hb => h b (by simp [hb])))

/-- For two or more bins, the derivative exists even at every integer knot. -/
theorem cumulative_deriv (ks : List ℕ) (h : 2 ≤ ks.length) (y : ℝ) :
    HasDerivAt (cumulative approx ks) (slice approx ks y) y := by
  have hn : ks ≠ [] := by intro hh; simp [hh] at h
  rw [cumulative_eq,slice_eq ks hn]
  exact eval_deriv (terms ks) (fun a ha => le_trans h (term_order ks a ha)) y

end OddCells
