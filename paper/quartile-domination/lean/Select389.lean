import Tangent389

/-! A single designated neighbour of minimum exponent suffices. The sum
of the resulting logarithms only uses the degree sequence. -/
open Finset SimpleGraph
namespace WoW389.Grid
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Valid (t : ℕ) (a : ℝ) (L : ℕ → Lens) : Prop :=
  ∀ d, 3 ≤ d → Legal t d a (L d) ∧ 0 < selfProb t d

def quantity (t : ℕ) (L : ℕ → Lens) (u : V) :=
  selfProb t (G.degree u) * ∏ v ∈ highN G u, (L (G.degree v)).gain

def value (t : ℕ) (L : ℕ → Lens) (d : ℕ) :=
  selfProb t d * (L d).gain ^ d

omit [DecidableEq V] in
theorem score_pos (hz : low G = ∅) {t : ℕ} {a : ℝ} {L : ℕ → Lens}
    (ht : t ≤ 700) (h : Valid t a L) (u : V) : 0 < score G t u :=
  mul_pos (h _ (high_only G hz u)).2 (prod_pos fun _ hv =>
    ((h _ (mem_filter.mp hv).2).1).near ht)

omit [DecidableEq V] in
theorem quantity_pos (hz : low G = ∅) {t : ℕ} {a : ℝ} {L : ℕ → Lens}
    (h : Valid t a L) (u : V) : 0 < quantity G t L u :=
  mul_pos (h _ (high_only G hz u)).2 (prod_pos fun _ hv =>
    (h _ (mem_filter.mp hv).2).1.gain_pos)

set_option maxRecDepth 4096 in
omit [DecidableEq V] in
theorem quantity_power (hz : low G = ∅) {t : ℕ} {a : ℝ} {L : ℕ → Lens}
    (ht : t ≤ 700) (h : Valid t a L) (u : V) {r : ℕ} (hr : r ≤ 128)
    (hm : ∀ v ∈ highN G u, r ≤ (L (G.degree v)).exponent) :
    quantity G t L u ^ 128 ≤ score G t u ^ r := by
  unfold quantity score
  rw [mul_pow,mul_pow,← prod_pow,← prod_pow]
  have hs := (h _ (high_only G hz u)).2
  refine mul_le_mul (pow_le_pow_of_le_one hs.le (self_mem ht _).2 hr) ?_ ?_
    (pow_nonneg hs.le _)
  · refine prod_le_prod₀ (fun v hv => pow_nonneg (h _ (mem_filter.mp hv).2).1.gain_pos.le _)
      (fun v hv => ?_)
    exact (h _ (mem_filter.mp hv).2).1.lifted.trans
      (pow_le_pow_of_le_one (near_mem ht _).1 (near_mem ht _).2 (hm v hv))
  · exact prod_nonneg fun v hv => pow_nonneg (h _ (mem_filter.mp hv).2).1.gain_pos.le _

omit [DecidableEq V] in
theorem high_full (hz : low G = ∅) (u : V) : highN G u = G.neighborFinset u :=
  filter_true_of_mem fun v _ => high_only G hz v

theorem choose_near (hz : low G = ∅) {t : ℕ} {a : ℝ} {L : ℕ → Lens}
    (hl : 574 ≤ t) (ht : t ≤ 700) (ha : 0 < a) (h : Valid t a L) (u : V) :
    ∃ v ∈ highN G u, a * (1 + Real.log (quantity G t L u) - Real.log a) ≤
      avg (income G t u v) := by
  have hne : (highN G u).Nonempty := by
    rw [← card_pos,high_full G hz,card_neighborFinset_eq_degree]
    exact lt_of_lt_of_le (by decide : 0 < 3) (high_only G hz u)
  obtain ⟨v,hv,hmin⟩ := exists_min_image (highN G u) (fun v => (L (G.degree v)).exponent) hne
  have hk := (h _ (mem_filter.mp hv).2).1
  have hpow := quantity_power G hz ht h u hk.exp_hi hmin
  have htan := scalar_tangent ha hk.ratio_pos (score_pos G hz ht h u) (quantity_pos G hz h u)
    hk.exp_lo hk.exp_hi hk.tangent hpow
  refine ⟨v,hv,htan.trans (le_trans ?_ (exception_bound G hl ht u v hv hk.paid))⟩
  have eq : score G t u = nearProb t (G.degree v) * ordinary G t u v := by
    unfold score ordinary
    rw [mul_left_comm,mul_prod_erase _ (fun z => nearProb t (G.degree z)) hv]
  have ho : 0 ≤ ordinary G t u v := mul_nonneg (self_mem ht _).1
    (prod_nonneg fun _ _ => (near_mem ht _).1)
  rw [eq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hk.gate ho

omit [DecidableEq V] in
theorem quantity_prod (hz : low G = ∅) (t : ℕ) (L : ℕ → Lens) :
    ∏ u, quantity G t L u = ∏ u, value t L (G.degree u) := by
  have he : ∀ u, ∏ v ∈ highN G u, (L (G.degree v)).gain =
      ∏ v : V, if G.Adj u v then (L (G.degree v)).gain else 1 := by
    intro u
    rw [high_full G hz,G.neighborFinset_eq_filter,prod_filter]
  have h' : ∀ v, ∏ u : V, (if G.Adj u v then (L (G.degree v)).gain else 1) =
      (L (G.degree v)).gain ^ G.degree v := by
    intro v
    rw [← prod_filter,prod_const]
    have eq : (univ.filter fun u => G.Adj u v) = G.neighborFinset v := by
      ext u
      rw [G.mem_neighborFinset]
      simp [adj_comm]
    rw [eq,card_neighborFinset_eq_degree]
  simp only [quantity,he,value,prod_mul_distrib]
  congr 1
  rw [prod_comm]
  exact prod_congr rfl fun v _ => h' v

theorem priced (hz : low G = ∅) (hn : Fintype.card V ≤ 60 * mult G)
    {t : ℕ} {a : ℝ} {L : ℕ → Lens} (hl : 574 ≤ t) (ht : t ≤ 700) (ha : 0 < a)
    (h : Valid t a L) (hs : a^(60*mult G) ≤ ∏ u, value t L (G.degree u)) :
    ∃ v, Adequate G t v a := by
  choose v hv hgain using choose_near G hz hl ht ha h
  refine ⟨v,hv,?_⟩
  rw [← quantity_prod G hz t L] at hs
  have hg := Real.log_le_log (pow_pos ha _) hs
  rw [Real.log_pow,Real.log_prod (fun u _ => (quantity_pos G hz h u).ne')] at hg
  have hb := sum_le_sum (s := univ) fun u _ => hgain u
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,card_univ] at hb
  have hc : (Fintype.card V:ℝ) ≤ 60*mult G := by exact_mod_cast hn
  have hpad := mul_le_mul_of_nonneg_left (unit_tangent ha) (sub_nonneg.mpr hc)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hg
  unfold profit
  linarith only [hb,hpad,mul_le_mul_of_nonneg_left hg ha.le]

#print axioms choose_near
#print axioms priced
end
end WoW389.Grid
