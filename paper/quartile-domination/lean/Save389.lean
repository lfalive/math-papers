import Sweep389
open SimpleGraph Finset
namespace WoW389.Batch
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def strength (t : ℕ) := ∑ u, score G t u

theorem saved (t l k : ℕ) (ht : t < 50) (hl : t+l ≤ 50) (hk : 0 < k) :
    3*(k:ℝ)*gamma G + 3*(k:ℝ)*((∑ i ∈ range l, strength G (t+i+1))/50) +
      2*(rate t * strength G t) ≤
      slope t k * (Fintype.card V:ℝ) + 3*(k:ℝ)*(low G).card +
        (mult G:ℝ)*series (rate t) k 3 := by
  have hh := avg_mono
    (f := fun x => 3*(k:ℝ)*gamma G + 3*(k:ℝ)*(totalDrop G t l x) + 2*(spare G t x).card)
    (g := fun x => (3*(k:ℝ)-2)*(seed t x).card + 2*(Fintype.card V:ℝ) +
       3*(k:ℝ)*(low G).card + ∑ v, bill G k (seed t x) v)
    (sweep_cost G t l k hl hk)
  rw [avg_add,avg_add,avg_const,avg_scale,avg_scale,
    avg_add,avg_add,avg_add,avg_const,avg_const,avg_scale,
    avg_seed t ht.le,avg_sum univ (fun v x => bill G k (seed t x) v)] at hh
  simp_rw [avg_bill G t k ht.le] at hh
  have ha := mul_le_mul_of_nonneg_left (drop_pay G t l hl) (by positivity : 0 ≤ 3*(k:ℝ))
  unfold strength slope
  linarith only [ha,hh,spare_bound G t ht.le,total_due G ht hk]

/-- A short integer certificate for a uniform lower bound on one term. -/
def Certified (t m y : ℕ) : Prop := ∃ b : ℕ, t ≤ 43 ∧ b ≤ 1000 ∧
  3*10^110*b^63 ≤ 2*accu t 90*1000^63 ∧ 0 < y ∧ y ≤ 1000 ∧ y^m*1000^63 ≤ b^63*1000^m

omit [DecidableEq V] in
theorem from_cert {t m y : ℕ} (hm : m*mult G ≤ Fintype.card V)
    (hc : Certified t m y) :
    (Fintype.card V:ℝ)*((y:ℝ)/1000) ≤ strength G t := by
  obtain ⟨b,ht,hb,he,hy,hz,hcmp⟩ := hc
  have hh : ((y:ℝ)/1000)^m ≤ ((b:ℝ)/1000)^63 := by
    rw [div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hcmp
  refine avg_ge_of_prod (by positivity) ?_ ?_
  · intro v
    have h := show t ≤ 50 by omega
    exact mul_nonneg (self_mem h _).1 (prod_nonneg fun _ _ => (near_mem h _).1)
  · apply le_trans _ (score_lower G ht he hb)
    apply le_trans (pow_le_pow_of_le_one (by positivity : 0 ≤ (y:ℝ)/1000)
      (by have hz' : (y:ℝ) ≤ 1000 := by exact_mod_cast hz
          linarith) hm)
    rw [pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hh _

/-- Total over all removal layers, in thousandths. -/
def schedule (m t l y : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i ∈ range l, Certified (t+i+1) m (f i)) ∧ ∑ i ∈ range l, f i = y

omit [DecidableEq V] in
theorem pay_schedule {t l m y : ℕ} (hm : m*mult G ≤ Fintype.card V)
    (hc : schedule m t l y) :
    (Fintype.card V:ℝ)*((y:ℝ)/1000) ≤ ∑ i ∈ range l, strength G (t+i+1) := by
  obtain ⟨f,hf,rfl⟩ := hc
  rw [Nat.cast_sum,div_eq_mul_inv,sum_mul,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← div_eq_mul_inv]
  exact from_cert G hm (hf _ hi)
end
end WoW389.Batch
#print axioms WoW389.Batch.saved
