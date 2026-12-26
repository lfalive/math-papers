import BinRaw389

/-! Sorting a price schedule by the degree multiplicity. -/
open Finset SimpleGraph
namespace WoW389.Lottery
noncomputable section
open Pri.Arith
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem degree_sum (c : ℕ → ℝ) (J : ℕ) (t A : ℝ)
    (hi : ∀ d, J+3 ≤ d → c d ≤ t)
    (hb : ∀ d ∈ Ico 3 (J+3), t ≤ c d) (hl : ∀ d ≤ 2, c d ≤ A) :
    ∑ v, c (G.degree v) ≤
      (↑(low G).card:ℝ)*A + (Fintype.card V-(↑(low G).card:ℝ))*t +
        (mult G:ℝ) * ∑ d ∈ Ico 3 (J+3), (c d - t) := by
  let p := fun v => G.degree v ≤ 2
  let D := Ico 3 (J+3)
  have h : ∀ v : V, c (G.degree v) ≤ ind (p v)*A + (1-ind (p v))*t +
      ∑ d ∈ D, ind (G.degree v = d)*(c d-t) := by
    intro v
    by_cases h0 : p v
    · have hz : ∀ d ∈ D, G.degree v ≠ d := fun d hd =>
        (lt_of_le_of_lt h0 (mem_Ico.mp hd).1).ne
      have he : ∑ d ∈ D, ind (G.degree v = d)*(c d-t) = 0 := sum_eq_zero
        (fun d hd => by rw [ind_false _ (hz d hd),zero_mul])
      simpa [h0,he] using hl _ h0
    · rw [ind_false _ h0]
      by_cases h1 : J+3 ≤ G.degree v
      · have he : ∑ d ∈ D, ind (G.degree v = d)*(c d-t) = 0 := sum_eq_zero
          (fun d hd => by rw [ind_false _ ((mem_Ico.mp hd).2.trans_le h1).ne',zero_mul])
        simpa [he] using hi _ h1
      · have hv : G.degree v ∈ D := mem_Ico.mpr ⟨by unfold p at h0; omega,by omega⟩
        rw [sum_eq_single_of_mem (G.degree v) hv
          (fun _ _ hn => by rw [ind_false _ (Ne.symm hn),zero_mul]),ind_true _ rfl]
        linarith
  refine (sum_le_sum (s := univ) (fun v _ => h v)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,sum_sub_distrib,ind_sum,
    sum_const,card_univ,nsmul_eq_mul,mul_one,sum_comm (s := univ) (t := D),mul_sum]
  apply add_le_add le_rfl
  refine sum_le_sum fun d hd => ?_
  rw [← sum_mul,ind_sum]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (freq_le G d)) (sub_nonneg.mpr (hb d hd))

theorem initial_le {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (d : ℕ) : value p d ≤ 1 := by
  have h := value_mono hp (Nat.zero_le d)
  have e : value p 0 = 1 := by
    rw [value,bin_zero,mix]
    have a : due 0 0 = 1 := by norm_num [due,B,B0,digit,S]
    have b : due 1 0 = I := by norm_num [due,B,B1,digit,S,I]
    rw [a,b,alpha]
    ring
  exact h.trans_eq e

def table (z J : ℕ) := acc (fun j => up z (j+3) P) J

theorem table_le {z : ℕ} (hz : z ≤ P) (J : ℕ) :
    ∑ d ∈ Ico 3 (J+3), (P:ℝ)*value (prob z) d ≤ (table z J:ℝ) := by
  rw [sum_Ico_eq_sum_range,table,acc_eq,Nat.cast_sum,Nat.add_sub_cancel]
  exact sum_le_sum fun _ _ => by rw [Nat.add_comm 3]; exact up_ok hz _ _

omit [DecidableEq V] in
theorem degree_value {z : ℕ} (hz : z ≤ P) (J : ℕ) :
    (P:ℝ) * ∑ v, value (prob z) (G.degree v) ≤ (low G).card * (P:ℝ) +
      ((Fintype.card V:ℝ)-(low G).card-J*mult G) * (P * value (prob z) (J+3)) +
      mult G * (table z J:ℝ) := by
  let c := fun d => (P:ℝ) * value (prob z) d
  have hm : Antitone c := fun _ _ h =>
    mul_le_mul_of_nonneg_left (value_mono (prob_ok hz) h) Ppos.le
  have hl : ∀ d ≤ 2, c d ≤ (P:ℝ) := fun d _ =>
    mul_le_of_le_one_right Ppos.le (initial_le (prob_ok hz) d)
  have e := degree_sum G c J (c (J+3)) P (fun _ h => hm h)
    (fun _ h => hm (mem_Ico.mp h).2.le) hl
  rw [sum_sub_distrib,sum_const,Nat.card_Ico,Nat.add_sub_cancel,nsmul_eq_mul] at e
  rw [mul_sum]
  have ht : ∑ d ∈ Ico 3 (J+3), c d ≤ (table z J:ℝ) := table_le hz J
  refine e.trans ?_
  change _ ≤ _ + _ * c (J+3) + _
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (mult G))]

#print axioms degree_value
end
end WoW389.Lottery
