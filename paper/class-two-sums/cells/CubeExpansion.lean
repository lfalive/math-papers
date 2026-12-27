import CellPolynomial

noncomputable section
namespace OddCells
open MeasureTheory

def pairTerm (p : ℕ → ℝ → ℝ) (n q : ℕ) (y : ℝ) : ℝ :=
  p q 0 * T (n+q+1) y - p q 1 * T (n+q+1) (y-1)

/-- Repeated integration by parts. All endpoint derivatives enter with a
plus sign at the lower endpoint and a minus sign at the upper endpoint. -/
theorem integrate_jet {p : ℕ → ℝ → ℝ} (h : ∀ q x, HasDerivAt (p q) (p (q+1) x) x)
    (D : ℕ) (stop : p D = fun _ => 0) (n : ℕ) (y : ℝ) :
    foldBin (p 0) (T n) y = ∑ q ∈ Finset.range D, pairTerm p n q y := by
  induction D generalizing n p with
  | zero => simp [stop,foldBin]
  | succ D ih =>
    have hc : Continuous (p 1) :=
      continuous_iff_continuousAt.mpr fun x => (h 1 x).continuousAt
    have hrec := ih (p := fun i => p (i+1)) (fun i => h (i+1)) stop (n+1)
    rw [integrate_step (h 0) hc, hrec, Finset.sum_range_succ',add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply Finset.sum_congr rfl
      intro q _
      simp only [pairTerm,show n+1+q = n+(q+1) by omega]
    · simp [pairTerm]

/-- An uncollected term in the product of endpoint derivative polynomials.
The exponent already includes the number of factors. -/
structure Term where
  shift : ℕ
  exponent : ℕ
  coefficient : ℝ

def unitTerm : Term := ⟨0,0,1⟩

def Term.advance (a : Term) (k q : ℕ) : List Term :=
  [⟨a.shift, a.exponent+q+1, a.coefficient * jet k q 0⟩,
   ⟨a.shift+1, a.exponent+q+1, -(a.coefficient * jet k q 1)⟩]

def Term.expand (a : Term) (k : ℕ) : List Term :=
  (List.range 8).flatMap (a.advance k)

def terms : List ℕ → List Term
  | [] => [unitTerm]
  | k::ks => (terms ks).flatMap (fun a => a.expand k)

def Term.value (a : Term) (s : ℕ) (y : ℝ) : ℝ :=
  a.coefficient * T (a.exponent-s) (y-a.shift)

def evaluate (ts : List Term) (s : ℕ) (y : ℝ) : ℝ :=
  (ts.map fun a => a.value s y).sum

theorem eval_nil (s : ℕ) (y : ℝ) : evaluate [] s y = 0 := rfl

theorem eval_cons (a : Term) (as : List Term) (s : ℕ) (y : ℝ) :
    evaluate (a::as) s y = a.value s y + evaluate as s y := by
  simp [evaluate]

theorem eval_append (ts us : List Term) (s : ℕ) (y : ℝ) :
    evaluate (ts++us) s y = evaluate ts s y + evaluate us s y := by
  simp [evaluate]

theorem expansion_sum (a : Term) (k s : ℕ) (y : ℝ) :
    evaluate (a.expand k) s y =
      ∑ q ∈ Finset.range 8,
       (a.coefficient * jet k q 0 * T (a.exponent+q+1-s) (y-a.shift) -
         a.coefficient * jet k q 1 * T (a.exponent+q+1-s) (y-a.shift-1)) := by
  unfold Term.expand
  generalize 8 = D
  induction D with
  | zero => simp [evaluate]
  | succ D ih =>
    rw [Finset.sum_range_succ,List.range_succ,List.flatMap_append,eval_append,ih]
    refine congrArg (fun u => _ + u) ?_
    simp [Term.advance,eval_cons,eval_nil,Term.value,sub_eq_add_neg,add_assoc,add_comm]

theorem expansion_integral (a : Term) (k s : ℕ) (hs : s ≤ a.exponent) (y : ℝ) :
    foldBin (jet k 0) (a.value s) y = evaluate (a.expand k) s y := by
  have h := integrate_jet (jet_deriv k) 8 (jet_stop k) (a.exponent-s) (y-a.shift)
  have he : foldBin (jet k 0) (a.value s) y =
      a.coefficient * foldBin (jet k 0) (T (a.exponent-s)) (y-a.shift) := by
    unfold foldBin
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [Term.value,sub_right_comm y x (a.shift:ℝ)]
    ring
  rw [he,h,Finset.mul_sum,expansion_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [pairTerm,show a.exponent-s+q+1 = a.exponent+q+1-s by omega]
  ring

theorem term_integrable (a : Term) (k s : ℕ) (y : ℝ) :
    IntervalIntegrable (fun x => jet k 0 x * a.value s (y-x)) volume 0 1 := by
  have ha : Antitone (fun x => T (a.exponent-s) (y-x-a.shift)) :=
    fun _ _ h => T_mono _ (sub_le_sub_right (sub_le_sub_left h y) _)
  have hi : IntervalIntegrable (fun x => a.value s (y-x)) volume 0 1 :=
    ha.intervalIntegrable.const_mul a.coefficient
  exact hi.continuousOn_mul (jet_cont k 0).continuousOn

theorem sum_integrable (ts : List Term) (k s : ℕ) (y : ℝ) :
    IntervalIntegrable (fun x => jet k 0 x * evaluate ts s (y-x)) volume 0 1 := by
  induction ts with
  | nil => simp [eval_nil]
  | cons a as ih =>
    simp only [eval_cons,mul_add]
    exact (term_integrable a k s y).add ih

theorem expand_integral (ts : List Term) (k s : ℕ) (hs : ∀ a ∈ ts, s ≤ a.exponent) (y : ℝ) :
    foldBin (jet k 0) (evaluate ts s) y =
      evaluate (ts.flatMap (fun a => a.expand k)) s y := by
  induction ts with
  | nil => simp [foldBin,eval_nil]
  | cons a as ih =>
    have h1 := expansion_integral a k s (hs a (by simp)) y
    have h2 := ih (fun b hb => hs b (by simp [hb]))
    unfold foldBin at *
    simp only [List.flatMap_cons,eval_append,eval_cons,mul_add]
    rw [intervalIntegral.integral_add (term_integrable a k s y) (sum_integrable as k s y),h1,h2]

theorem term_order (ks : List ℕ) (a : Term) (ha : a ∈ terms ks) :
    ks.length ≤ a.exponent := by
  induction ks generalizing a with
  | nil => simp
  | cons k ks ih =>
    rw [terms] at ha
    obtain ⟨b,hb,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨q,_,ha⟩ := List.mem_flatMap.mp ha
    specialize ih b hb
    simp only [Term.advance,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl <;> simp only [List.length_cons] <;> omega

end OddCells
