import Series389
open SimpleGraph Finset
namespace WoW389.Batch
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def slope (t k : ℕ) := 3*(k:ℝ)*(1-rate t)+2*rate t

omit [DecidableEq V] in
theorem total_due {t k : ℕ} (ht : t < 50) (hk : 0 < k) :
    ∑ v, due (rate t) k (G.degree v) ≤ (mult G:ℝ)*series (rate t) k 3 := by
  have hr : 0 ≤ rate t := (rate_mem ht.le).1
  have hs : rate t < 1 := by
    have h : (t:ℝ)<50 := by exact_mod_cast ht
    rw [rate]
    linarith
  rw [← sum_fiberwise_of_maps_to' (deg_in G) (due (rate t) k)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (partial_sum hr hs hk (Fintype.card V))
    (by positivity : 0 ≤ (mult G:ℝ)))
  rw [mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (due_nn hr hs hk _)
  exact_mod_cast freq_le G d

theorem estimate {t k : ℕ} (ht : t < 50) (hk : 0 < k) :
    3*(k:ℝ)*gamma G ≤ slope t k * Fintype.card V + 3*(k:ℝ)*(low G).card*rate t +
      (mult G:ℝ)*series (rate t) k 3 := by
  apply (batch G t k ht.le hk).trans
  exact add_le_add le_rfl (total_due G ht hk)

structure Row (q s u t k : ℕ) : Prop where
  time : t < 50
  len : 0 < k
  left : slope t k*(s:ℝ) + 100*series (rate t) k 3 < 100*3*(k:ℝ)*q
  right : slope t k*(u:ℝ) + 100*3*(k:ℝ)*rate t ≤ 100*3*(k:ℝ)*2

theorem threshold (hc : G.Connected) (hn : 2 < Fintype.card V) (hf : fails G)
    {q s u t k : ℕ} (hq : quart G = q) (h : Row q s u t k) :
    s*mult G + u*(low G).card < 100*Fintype.card V := by
  have hm : (2:ℝ) ≤ mult G := by exact_mod_cast mult_ge G hc hn
  have hg : (mult G:ℝ) * ((q:ℝ)+(low G).card) ≤ gamma G := by
    rw [← hq]
    exact_mod_cast (show mult G*(quart G + (low G).card) ≤ gamma G from hf)
  have ha : 0 ≤ (low G).card := Nat.zero_le _
  have hm' : 0 < (mult G:ℝ) := by linarith
  have hs : 0 ≤ slope t k := by
    have r := rate_mem h.time.le
    unfold slope
    have h' : 0 ≤ 1-rate t := by linarith
    have : 0 ≤ rate t := r.1
    positivity
  have hb := (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 3*(k:ℝ))).trans
    (estimate G h.time h.len)
  by_contra! he
  have he' : 100*(Fintype.card V:ℝ) ≤ (s:ℝ)*mult G + (u:ℝ)*(low G).card := by
    exact_mod_cast he
  have h₁ := mul_le_mul_of_nonneg_left he' hs
  have h₂ := mul_lt_mul_of_pos_right h.left hm'
  have h₃ := mul_le_mul_of_nonneg_right h.right (by positivity : 0 ≤ ((low G).card:ℝ))
  have h₄ := mul_le_mul_of_nonneg_right hm
    (by positivity : 0 ≤ 100*3*(k:ℝ)*(low G).card)
  linarith only [hb,h₁,h₂,h₃,h₄]
end
end WoW389.Batch
#print axioms WoW389.Batch.threshold
