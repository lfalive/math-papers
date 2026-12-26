import Mean389
open SimpleGraph Finset
namespace WoW389.Batch
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def stream (r : ℝ) (k d i : ℕ) : ℝ :=
  r^d * ((3*(k:ℝ)-2)*r + (3*(k:ℝ)-2*i)*((d:ℝ)*(1-r)+r)) / (1-r)

def offset (r : ℝ) (d : ℕ) : ℝ :=
  2*r^d*r*((d:ℝ)*(1-r)+1+r)/(1-r)^2

def series (r : ℝ) (k d : ℕ) : ℝ :=
  if d < k then stream r k d d - offset r d + offset r k
  else stream r k d k

theorem under (r : ℝ) (k d : ℕ) (h : d ≤ k) :
    series r k d = stream r k d d - offset r d + offset r k := by
  rcases lt_or_eq_of_le h with he|he
  · rw [series,ite_eq_left he]
  · subst k; simp [series]

theorem over (r : ℝ) (k d : ℕ) (h : k ≤ d) :
    series r k d = stream r k d k := by simp [series,not_lt.mpr h]

theorem next {r : ℝ} (hr : r < 1) (k d : ℕ) (h : 3 ≤ d) :
    due r k d + series r k (d+1) = series r k d := by
  have hp : 0 < 1-r := by linarith
  rw [due,ite_eq_left h]
  by_cases hd : d < k
  · rw [min_eq_right hd.le,under _ _ _ hd,under _ _ _ hd.le]
    unfold stream offset
    simp only [pow_succ,Nat.cast_succ]
    field_simp
    ring
  · rw [min_eq_left (by omega),over _ _ _ (by omega),over _ _ _ (by omega)]
    unfold stream
    simp only [pow_succ,Nat.cast_succ]
    field_simp
    ring

theorem due_nn {r : ℝ} (hr : 0 ≤ r) (hs : r < 1) {k : ℕ} (hk : 0 < k) (d : ℕ) :
    0 ≤ due r k d := by
  have h1 : 0 < 1-r := by linarith
  have h2 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h3 : ((min k d:ℕ):ℝ) ≤ k := by exact_mod_cast min_le_left k d
  have h4 : 0 ≤ 3*(k:ℝ)-2 := by linarith
  have h5 : 0 ≤ 3*(k:ℝ)-2*(min k d:ℕ) := by linarith
  unfold due
  split <;> positivity

theorem series_nn {r : ℝ} (hr : 0 ≤ r) (hs : r < 1) {k : ℕ} (hk : 0 < k)
    (d : ℕ) (hd : 3 ≤ d) : 0 ≤ series r k d := by
  suffices hh : ∀ i j : ℕ, 3 ≤ j → k ≤ j+i → 0 ≤ series r k j from
    hh k d hd (by omega)
  intro i
  induction i with
  | zero =>
    intro j _ hj
    rw [over _ _ _ (by omega),stream]
    have h1 : 0 < 1-r := by linarith
    have h2 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have h3 : 0 ≤ 3*(k:ℝ)-2 := by linarith
    have h4 : 0 ≤ 3*(k:ℝ)-2*k := by linarith
    positivity
  | succ i ih =>
    intro j hj hj'
    rw [← next hs _ _ hj]
    exact add_nonneg (due_nn hr hs hk _) (ih _ (by omega) (by omega))

theorem partial_sum {r : ℝ} (hr : 0 ≤ r) (hs : r < 1) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ∑ d ∈ range n, due r k d ≤ series r k 3 := by
  have he : ∑ d ∈ range n, due r k d + series r k (max n 3) = series r k 3 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_assoc]
      by_cases hd : 3 ≤ n
      · rw [max_eq_left (by omega),next hs _ _ hd]
        rwa [max_eq_left hd] at ih
      · rw [max_eq_right (by omega),show due r k n = 0 by simp [due,hd],zero_add]
        rwa [max_eq_right (by omega)] at ih
  exact (le_add_of_nonneg_right (series_nn hr hs hk _ (le_max_right _ _))).trans he.le
end
end WoW389.Batch
#print axioms WoW389.Batch.partial_sum
