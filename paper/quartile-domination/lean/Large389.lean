import Global389
open Finset SimpleGraph
namespace WoW389
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem nonneg_score {t : ℕ} (ht : t ≤ 50) :
    (0 : ℝ) ≤ ∑ u, score G t u :=
  sum_nonneg fun _ _ => mul_nonneg (self_mem ht _).1
    (prod_nonneg fun _ _ => (near_mem ht _).1)

theorem baseBound :
    (gamma G : ℝ) ≤ (Fintype.card V : ℝ)*(9/50) + (low G).card +
      (mult G:ℝ) * reserve 3 := by
  have r := budget G
  norm_num [rate] at r
  linarith only [r,fee_bound G,nonneg_score G (by decide : 42 ≤ 50),
    nonneg_score G (by decide : 43 ≤ 50)]

theorem betterBound (hn : 63*mult G ≤ Fintype.card V) :
    (gamma G:ℝ) ≤ (Fintype.card V:ℝ) * (9/50-158/50000) + (low G).card +
      (mult G:ℝ)*reserve 3 := by
  have h := score_sum G (b:=108) (by decide : 42 ≤ 43) prefix42 hn (by decide) (by decide)
  have i := score_sum G (b:=50) (by decide : 43 ≤ 43) prefix43 hn (by decide) (by decide)
  have r := budget G
  norm_num [rate] at r
  norm_num at h i
  linarith only [r,fee_bound G,h,i]

theorem middleBound (hn : 62*mult G ≤ Fintype.card V) :
    (gamma G:ℝ) ≤ (Fintype.card V:ℝ) * (9/50-40/50000) + (low G).card +
      (mult G:ℝ)*reserve 3 := by
  have hprod : (40/1000:ℝ)^Fintype.card V ≤ ∏ v, score G 42 v := by
    refine le_trans (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 40/1000) (by norm_num) hn) ?_
    refine le_trans ?_ (score_lower G (t:=42) (b:=108) (by decide) prefix42 (by decide))
    rw [pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have hh : (Fintype.card V:ℝ)*(40/1000) ≤ ∑ v, score G 42 v :=
    avg_ge_of_prod (by norm_num)
      (fun v => mul_nonneg (self_mem (by decide : 42 ≤ 50) _).1
        (prod_nonneg fun _ _ => (near_mem (by decide : 42 ≤ 50) _).1)) hprod
  have r := budget G
  norm_num [rate] at r
  linarith only [r,fee_bound G,hh,nonneg_score G (by decide : 43 ≤ 50)]

theorem large (hc : G.Connected) (hn : 2 < Fintype.card V)
    (hq : 18 ≤ quart G) :
    gamma G + 1 ≤ mult G * (quart G + (low G).card) := by
  have h₁ := mult_ge G hc hn
  have h₂ := quart_range G hn
  have hm : (2 : ℝ) ≤ mult G := by exact_mod_cast h₁
  have ha : (0:ℝ) ≤ (low G).card := by positivity
  have hma := mul_le_mul_of_nonneg_right hm ha
  have sq : (18:ℝ) ≤ quart G := by exact_mod_cast hq
  have hn' : (Fintype.card V:ℝ) ≤ 4*((low G).card + ((quart G:ℝ)-2)*mult G) := by
    have e : (Fintype.card V:ℝ) ≤ ((4*((low G).card+(quart G-2)*mult G):ℕ):ℝ) := by
      exact_mod_cast h₂
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega)] at e
    norm_num at e
    exact e
  suffices g : (gamma G:ℝ) < (mult G:ℝ)*((quart G:ℝ)+(low G).card) by
    exact (show gamma G < mult G * (quart G + (low G).card) by exact_mod_cast g)
  have hmq := mul_le_mul_of_nonneg_right sq (show (0:ℝ) ≤ mult G by positivity)
  by_cases n : 63 * mult G ≤ Fintype.card V
  · have h := betterBound G n
    norm_num [reserve,rate] at h
    linarith only [h,hn',hmq,hma,hm,ha]
  · have n' : (Fintype.card V:ℝ) < 63 * (mult G:ℝ) := by exact_mod_cast lt_of_not_ge n
    by_cases h62 : 62*mult G ≤ Fintype.card V
    · have h := middleBound G h62
      norm_num [reserve,rate] at h
      linarith only [h,n',hmq,hma,hm,ha]
    · have h := baseBound G
      have n'' : (Fintype.card V:ℝ) < 62 * (mult G:ℝ) := by exact_mod_cast lt_of_not_ge h62
      norm_num [reserve,rate] at h
      linarith only [h,n'',hmq,hma,hm,ha]

end WoW389
#print axioms WoW389.large
