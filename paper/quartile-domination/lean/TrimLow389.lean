import GuardLow389

/-! Degree charges at the fourteenth and fifteenth quartile degrees,
including necessary conditions on both low vertices and graph order. -/
open Finset SimpleGraph
namespace WoW389.Lottery
noncomputable section
open Pri.Arith

def schedule (J t b : ℕ) : Prop :=
  basePrice ≤ t ∧ (J ≤ 55) ∧
  allBelow (fun j => decide ((j<J → t ≤ budget (j+3)) ∧ (J ≤ j → budget (j+3) ≤ t))) 55 = true ∧
  acc (fun j => budget (j+3)) J + 21163 = b + J*t

instance (J t b : ℕ) : Decidable (schedule J t b) := by unfold schedule; infer_instance

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem plan14 : schedule 44 177102 6087601 := by decide +kernel
theorem plan15 : schedule 50 176297 6125526 := by decide +kernel
theorem plan16 : schedule 55 175977 6142405 := by decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem on_schedule {J t b : ℕ} (hp : schedule J t b) :
    P * gamma G + (low G).card*t ≤ (low G).card*P + Fintype.card V*t + mult G*b := by
  obtain ⟨hbase,hJ,hord,hacc⟩ := hp
  let c := fun d => if d ≤ 2 then (P:ℝ) else (budget d:ℝ)
  have hc (d : ℕ) (hd : 3 ≤ d) : c d = (budget d:ℝ) := ite_eq_right (by omega)
  have hi : ∀ d, J+3 ≤ d → c d ≤ (t:ℝ) := by
    intro d hd
    rw [hc d (by omega),Nat.cast_le]
    by_cases h : 58 ≤ d
    · rw [budget_high h]
      exact hbase
    have hh := of_decide_eq_true (all_ok hord (d-3) (by omega))
    rw [Nat.sub_add_cancel (by omega : 3 ≤ d)] at hh
    exact hh.2 (by omega)
  have hb : ∀ d ∈ Ico 3 (J+3), (t:ℝ) ≤ c d := by
    intro d hd
    obtain ⟨hd,he⟩ := mem_Ico.mp hd
    have hh := of_decide_eq_true (all_ok hord (d-3) (by omega))
    rw [Nat.sub_add_cancel hd] at hh
    rw [hc d hd,Nat.cast_le]
    exact hh.1 (by omega)
  have hl : ∀ d ≤ 2, c d ≤ (P:ℝ) := fun d hd => le_of_eq (ite_eq_left hd)
  have hsum := degree_sum G c J t P hi hb hl
  have hacc' : (∑ d ∈ Ico 3 (J+3), c d) + 21163 = (b:ℝ) + J*t := by
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel]
    have he : ∀ i, c (3+i) = (budget (i+3):ℝ) := fun i => by
      rw [hc (3+i) (by omega),Nat.add_comm 3]
    simp_rw [he]
    rw [← Nat.cast_sum,← acc_eq]
    exact_mod_cast hacc
  rw [sum_sub_distrib,sum_const,Nat.card_Ico,Nat.add_sub_cancel,nsmul_eq_mul] at hsum
  have hu : (P:ℝ) * ∑ v, protectedPrice (G.degree v) ≤ ∑ v, c (G.degree v) := by
    rw [mul_sum]
    apply sum_le_sum
    intro v _
    by_cases hd : G.degree v ≤ 2
    · simp [protectedPrice,c,hd]
    rw [protectedPrice,ite_eq_right hd,hc _ (by omega)]
    exact budget_le (by omega)
  have h : (P:ℝ) * gamma G + (low G).card*(t:ℝ) ≤
      (low G).card*(P:ℝ) + Fintype.card V*(t:ℝ) + mult G*(b:ℝ) := by
    linarith only [universal_pairs G rounding,hu,hsum,congrArg (fun a => (mult G:ℝ)*a) hacc']
  exact_mod_cast h

theorem fourteen (hc : G.Connected) (hn : 2 < Fintype.card V) (hf : fails G) (hq : quart G = 14) :
    44677 * mult G + 1000 * (low G).card < 1000 * Fintype.card V ∧
    (low G).card ≤ 2 ∧ (3 ≤ mult G → (low G).card ≤ 1) ∧
    (4 ≤ mult G → (low G).card = 0) := by
  have h := on_schedule G plan14
  rw [P] at h
  have hm := mult_ge G hc hn
  have hu := quart_range G hn
  unfold fails at hf
  rw [hq,mul_add] at hf
  rw [hq] at hu
  have h2 := Nat.mul_le_mul_right (low G).card hm
  refine ⟨by omega,?_,?_,?_⟩
  · by_contra! h3
    have := Nat.mul_le_mul_left (mult G) (show 3 ≤ (low G).card by omega)
    omega
  · intro h3
    have ht := Nat.mul_le_mul_right (low G).card h3
    by_contra! ha
    have := Nat.mul_le_mul_left (mult G) (show 2 ≤ (low G).card by omega)
    omega
  · intro h4
    have ht := Nat.mul_le_mul_right (low G).card h4
    by_contra! ha
    have := Nat.mul_le_mul_left (mult G) (show 1 ≤ (low G).card by omega)
    omega

theorem fifteen_split (hc : G.Connected) (hn : 2 < Fintype.card V) (hf : fails G)
    (hq : quart G = 15) :
    50338 * mult G + 1000 * (low G).card < 1000 * Fintype.card V ∧
    ((low G).card = 0 ∨ (mult G = 2 ∧ (low G).card = 1 ∧ Fintype.card V = 108)) := by
  have h := on_schedule G plan15
  rw [P] at h
  have hm := mult_ge G hc hn
  have hu := quart_range G hn
  unfold fails at hf
  rw [hq,mul_add] at hf
  rw [hq] at hu
  have h2 := Nat.mul_le_mul_right (low G).card hm
  refine ⟨by omega,?_⟩
  by_cases ha : (low G).card = 0
  · exact Or.inl ha
  have hm' := Nat.mul_le_mul_left (mult G) (show 1 ≤ (low G).card by omega)
  right
  by_cases he : mult G = 2
  · omega
  have := Nat.mul_le_mul_right (low G).card (show 3 ≤ mult G by omega)
  omega

#print axioms on_schedule
#print axioms fourteen
#print axioms fifteen_split
end
end WoW389.Lottery
