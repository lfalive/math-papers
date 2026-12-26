import Invoice389

/-! A modular target for the analytic certificate. The missing n−60m
term is carried at unit price, leaving a monotone final bound. -/
open Finset SimpleGraph
namespace WoW389.Grid
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def profit (t : ℕ) (a : V → V) := ∑ u, avg (income G t u (a u))

theorem raw_bound (a : ℕ → V → V) (ha : ∀ t ∈ Icc 574 630, ∀ u, a t u ∈ highN G u) :
    69*(gamma G:ℝ) + 69*((∑ t ∈ Ico 574 630, profit G (t+1) (a (t+1)))/700) +
    2*rate 574*profit G 574 (a 574) ≤
    (67*(1-rate 574)+2)*(Fintype.card V:ℝ) + 69*(low G).card +
      (mult G:ℝ) * Batch.series (rate 574) 23 3 := by
  have hh := avg_mono
    (f := fun x => 69*(gamma G:ℝ) + 69*net G (designated a x) x + 2*(free G (a 574) x).card)
    (g := fun x => 67*((seed 574 x).card:ℝ) + 2*(Fintype.card V:ℝ) +
      69*(low G).card + ∑ v, Batch.bill G 23 (seed 574 x) v)
    (fun x => invoice G (designated a x) (a 574) x)
  rw [avg_add,avg_add,avg_const,avg_scale,avg_scale,avg_add,avg_add,avg_add,avg_const,
    avg_const,avg_scale,avg_seed _ (by decide),avg_sum univ
      (fun v x => Batch.bill G 23 (seed 574 x) v),avg_net G a ha] at hh
  simp_rw [avg_bill G 574 23 (by decide)] at hh
  have free_gain := avg_free G (a 574) (ha _ (mem_Icc.mpr ⟨le_rfl,by decide⟩))
  have total : ∑ v, Batch.due (rate 574) 23 (G.degree v) ≤
      (mult G:ℝ)*Batch.series (rate 574) 23 3 := by
    have he : rate 574 = WoW389.rate 41 := by norm_num [rate,WoW389.rate]
    rw [he]
    exact Batch.total_due G (by decide) (by decide)
  unfold profit
  linarith only [hh,free_gain,total]

def tariff (B H : ℝ) :=
  (67*(1-rate 574)+2)*60 + Batch.series (rate 574) 23 3 -
    69*(60*B/700) - 2*rate 574*60*H

def Adequate (t : ℕ) (a : V → V) (p : ℝ) : Prop :=
  (∀ u, a u ∈ highN G u) ∧
    (Fintype.card V:ℝ) + 60*(mult G:ℝ)*p ≤ profit G t a + 60*mult G

theorem reduce (hz : low G = ∅) (hn : Fintype.card V ≤ 60*mult G) (p : ℕ → ℝ)
    (hp : ∀ t ∈ Icc 574 630, ∃ a, Adequate G t a (p t)) :
    69*(gamma G:ℝ) ≤
      (mult G:ℝ)*tariff (∑ t ∈ Ico 574 630, p (t+1)) (p 574) := by
  have he : ∀ t : ℕ, ∃ a : V → V, t ∈ Icc 574 630 → Adequate G t a (p t) := by
    intro t
    by_cases h : t ∈ Icc 574 630
    · obtain ⟨a,ha⟩ := hp t h
      exact ⟨a,fun _ => ha⟩
    · exact ⟨id,fun he => (h he).elim⟩
  choose a ha using he
  have hh := raw_bound G a (fun t ht => (ha t ht).1)
  rw [hz,card_empty,Nat.cast_zero] at hh
  have hhead := (ha 574 (mem_Icc.mpr ⟨le_rfl,by decide⟩)).2
  have hsum := sum_le_sum (s := Ico 574 630) fun t ht =>
    (ha (t+1) (by obtain ⟨_,_⟩ := mem_Ico.mp ht; rw [mem_Icc]; omega)).2
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    Nat.card_Ico,← mul_sum] at hsum
  have hn' : (Fintype.card V:ℝ) ≤ 60*mult G := by exact_mod_cast hn
  unfold tariff
  norm_num only [Nat.reduceSub,Nat.cast_ofNat] at hsum
  have eq : rate 574 = 41/50 := by norm_num [rate]
  generalize Batch.series (rate 574) 23 3 = C at hh ⊢
  rw [eq] at hh ⊢
  linarith only [hh,hhead,hsum,hn']

#print axioms raw_bound
#print axioms reduce
end
end WoW389.Grid
