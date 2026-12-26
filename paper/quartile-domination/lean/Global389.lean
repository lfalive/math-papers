import Tail389
import Mathlib.Tactic.LinearCombination

open Finset SimpleGraph
namespace WoW389
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem score_product (t : ℕ) :
    ∏ u, score G t u = ∏ u, factor t (G.degree u) := by
  have he : ∀ u, ∏ v ∈ highN G u, nearProb t (G.degree v) =
      ∏ v : V, if G.Adj u v then nearProb t (G.degree v) else 1 := by
    intro u
    unfold highN
    rw [prod_filter,G.neighborFinset_eq_filter,prod_filter]
    refine prod_congr rfl fun v _ => ?_
    by_cases e : 3 ≤ G.degree v <;> simp [e,nearProb]
  have h' : ∀ v, ∏ u : V, (if G.Adj u v then nearProb t (G.degree v) else 1) =
      nearProb t (G.degree v) ^ G.degree v := by
    intro v
    rw [← prod_filter,prod_const]
    have eq : (univ.filter fun u => G.Adj u v) = G.neighborFinset v := by
      ext u
      rw [G.mem_neighborFinset]
      simp [adj_comm]
    rw [eq,card_neighborFinset_eq_degree]
  simp only [score,he,factor,prod_mul_distrib]
  congr 1
  rw [prod_comm]
  exact prod_congr rfl fun v _ => h' v

omit [DecidableEq V] in
theorem deg_in (v : V) (_ : v ∈ univ) : G.degree v ∈ range (Fintype.card V) :=
  mem_range.mpr (degree_lt_card_verts _)

omit [DecidableEq V] in
theorem score_lower {t b : ℕ} (ht : t ≤ 43)
    (hb : 3 * 10^110 * b^63 ≤ 2 * accu t 90 * 1000^63)
    (hsize : b ≤ 1000) :
    ((b:ℝ)/1000)^(63*mult G) ≤ ∏ u, score G t u := by
  have ht' : t ≤ 50 := by omega
  have hz : 0 ≤ (b:ℝ)/1000 := by positivity
  have hz' : (b:ℝ)/1000 ≤ 1 := by
    have hh : (b:ℝ) ≤ 1000 := by exact_mod_cast hsize
    linarith
  rw [score_product,← prod_fiberwise_of_maps_to' (deg_in G) (factor t)]
  calc
    _ ≤ (∏ d ∈ range (Fintype.card V), factor t d)^mult G := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (factor_total ht hb _) _
    _ = ∏ d ∈ range (Fintype.card V), (factor t d)^mult G := prod_pow _ _ _ |>.symm
    _ ≤ _ := by
      apply prod_le_prod₀
      · intro d _
        exact pow_nonneg (factor_mem ht' d).1 _
      · intro d _
        rw [prod_const]
        exact pow_le_pow_of_le_one (factor_mem ht' d).1 (factor_mem ht' d).2 (freq_le G d)

omit [DecidableEq V] in
theorem avg_ge_of_prod {f : V → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : ∀ v, 0 ≤ f v) (hprod : a^Fintype.card V ≤ ∏ u, f u) :
    (Fintype.card V : ℝ) * a ≤ ∑ v, f v := by
  have hp := lt_of_lt_of_le (pow_pos ha _) hprod
  have ho : ∀ v, 0 < f v := by
    intro v
    refine lt_of_le_of_ne (hf v) ?_
    intro e
    have := prod_eq_zero (s := univ) (f := f) (mem_univ v) e.symm
    linarith
  have hlog := Real.log_le_log (pow_pos ha _) hprod
  rw [Real.log_prod (fun v _ => (ho v).ne'), Real.log_pow] at hlog
  have localBound : ∀ v, a*(Real.log (f v)-Real.log a) ≤ f v-a := by
    intro v
    have e := Real.log_le_sub_one_of_pos (div_pos (ho v) ha)
    rw [Real.log_div (ho v).ne' ha.ne'] at e
    rw [mul_comm,← le_div_iff₀ ha,sub_div,div_self ha.ne']
    exact e
  have hsum := sum_le_sum (s := univ) (fun v _ => localBound v)
  simp only [← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at hsum
  linarith only [hsum,mul_nonneg ha.le (sub_nonneg.mpr hlog)]

omit [DecidableEq V] in
theorem score_sum {t b : ℕ} (ht : t ≤ 43)
    (hb : 3 * 10^110 * b^63 ≤ 2 * accu t 90 * 1000^63)
    (hn : 63*mult G ≤ Fintype.card V) (hb0 : 0 < b) (hsize : b ≤ 1000) :
    (Fintype.card V : ℝ) * ((b:ℝ)/1000) ≤ ∑ u, score G t u := by
  refine avg_ge_of_prod (by positivity) ?_ (le_trans (pow_le_pow_of_le_one
    (show 0 ≤ (b:ℝ)/1000 by positivity)
    (show (b:ℝ)/1000 ≤ 1 by
      have hh : (b:ℝ) ≤ 1000 := by exact_mod_cast hsize
      linarith)
    hn) (score_lower G ht hb hsize))
  intro u
  have ht' : t ≤ 50 := by omega
  exact mul_nonneg (self_mem ht' _).1 (prod_nonneg fun v _ => (near_mem ht' _).1)

def reserve (d : ℕ) : ℝ :=
  (2*rate 41 + d*(1-rate 41))/(1-rate 41)*rate 41^d

theorem fee_sum (n : ℕ) : ∑ d ∈ range n, fee d ≤ reserve 3 := by
  have strong : ∑ d ∈ range n, fee d + reserve (max n 3) = reserve 3 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_assoc]
      by_cases h : 3 ≤ n
      · rw [max_eq_left h] at ih
        rw [max_eq_left (show 3 ≤ n+1 by omega)]
        have e : fee n + reserve (n+1) = reserve n := by
          unfold fee reserve ltTwo
          rw [ite_eq_left h,pow_succ,Nat.cast_add,Nat.cast_one]
          have hh : rate 41 ^ (n-1) * rate 41 = rate 41 ^ n := by
            rw [← pow_succ,Nat.sub_add_cancel (by omega)]
          unfold rate at *
          linear_combination (n:ℝ) * (1-41/50) * hh
        rw [e,ih]
      · rw [max_eq_right (by omega),show fee n = 0 by simp [fee,h],zero_add]
        rwa [max_eq_right (by omega)] at ih
  have h0 : 0 ≤ reserve (max n 3) := by
    unfold reserve rate
    norm_num
    positivity
  linarith

omit [DecidableEq V] in
theorem fee_bound : ∑ u, fee (G.degree u) ≤ (mult G:ℝ)*reserve 3 := by
  rw [← sum_fiberwise_of_maps_to' (deg_in G) fee]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fee_sum (Fintype.card V)) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro d _
  rw [sum_const,nsmul_eq_mul]
  have h : 0 ≤ fee d := by
    unfold fee
    split
    · exact mul_nonneg (rate_mem (by decide : 41 ≤ 50)).1 (two_mem (by decide : 41 ≤ 50) _).1
    · exact le_rfl
  apply mul_le_mul_of_nonneg_right _ h
  exact_mod_cast freq_le G d

end
end WoW389
#print axioms WoW389.score_sum
#print axioms WoW389.fee_bound
