import Pay389
import Degrees389
import Match389

/-! Degree multiplicity bound with a perfect matching. -/
open Finset SimpleGraph
namespace WoW389.Anchor
noncomputable section
open Pri.Arith

def gap : ℕ := 39973777303
def floorD := goalD 10

theorem total_check :
    acc (fun j => goalD (j+3)) 7 + floorD = gap ∧
    allBelow (fun j => decide (floorD ≤ goalD (j+3))) 7 = true ∧
    goalD 11 ≤ floorD ∧ 4000000000 ≤ floorD := by decide +kernel

theorem goal_total : ∑ d ∈ Ico 3 (7+3), (goalD d:ℝ) + floorD = (gap:ℝ) := by
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel,← Nat.cast_sum]
  simp_rw [Nat.add_comm 3,← acc_eq]
  exact_mod_cast total_check.1

theorem goal_high {d : ℕ} (hd : 10 ≤ d) : (goalD d:ℝ) ≤ floorD := by
  apply Nat.cast_le.mpr
  rcases (show d=10 ∨ d=11 ∨ 11<d by omega) with rfl|rfl|h
  · exact le_rfl
  · exact total_check.2.2.1
  rw [goalD,ite_eq_right h.not_ge]
  exact total_check.2.2.2

theorem goal_small {d : ℕ} (hd : d ∈ Ico 3 (7+3)) : (floorD:ℝ) ≤ goalD d := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hd
  have hh := all_ok total_check.2.1 (d-3) (by omega)
  rw [Nat.sub_add_cancel h1] at hh
  exact Nat.cast_le.mpr (of_decide_eq_true hh)

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem sum_prices (hn : Fintype.card V ≤ 8 * mult G) (hd : ∀ v, 3 ≤ G.degree v) :
    ∑ x, (goalD (G.degree x):ℝ) ≤ (gap:ℝ) * mult G := by
  have hz : low G = ∅ := eq_empty_of_forall_notMem fun x hx => (by
    have := (mem_filter.mp hx).2
    have := hd x
    omega)
  have h := Lottery.degree_sum G (fun d => (goalD d:ℝ)) 7 floorD 0
    (fun _ h => goal_high h) (fun _ h => goal_small h)
    (fun d h => by
      obtain rfl|rfl|rfl : d=0 ∨ d=1 ∨ d=2 := by omega
      all_goals norm_num [goalD,digit])
  rw [sum_sub_distrib,eq_sub_of_add_eq goal_total,hz,card_empty,Nat.cast_zero,sum_const,
    Nat.card_Ico,Nat.add_sub_cancel,nsmul_eq_mul,Nat.cast_ofNat] at h
  refine h.trans ?_
  have he : (Fintype.card V:ℝ) ≤ 8 * mult G := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) floorD)]

theorem priceSum (M : Mates G) (hd : ∀ x, 3 ≤ G.degree x) :
    S * (gamma G:ℝ) ≤ ∑ x, (goalD (G.degree x):ℝ) :=
  (M.seed_expect hd).trans (sum_le_sum fun x _ => M.expected x (hd x))

theorem eight (M : Mates G) (hn : Fintype.card V ≤ 8*mult G)
    (hd : ∀ x, 3 ≤ G.degree x) : 10000000000*gamma G ≤ 39973777303*mult G := by
  have h := (priceSum G M hd).trans (sum_prices G hn hd)
  rw [S,gap] at h
  exact_mod_cast h

omit [DecidableRel G.Adj] in
theorem of_cross {A : Finset V} (f : A ≃ ↥(Aᶜ)) (h : ∀ x, G.Adj x.val (f x).val) :
    Nonempty (Mates G) := by
  let p := fun x => if hx : x ∈ A then (f ⟨x,hx⟩).val
    else (f.symm ⟨x,mem_compl.mpr hx⟩).val
  have hl (z : A) : p z.val = (f z).val := by simp [p,z.property]
  have hr (z : ↥(Aᶜ)) : p z.val = (f.symm z).val := by simp [p,mem_compl.mp z.property]
  have hs (x : V) : (∃ z : A, x=z.val) ∨ (∃ z : ↥(Aᶜ), x=z.val) := by
    by_cases hx : x ∈ A
    · exact Or.inl ⟨⟨x,hx⟩,rfl⟩
    · exact Or.inr ⟨⟨x,mem_compl.mpr hx⟩,rfl⟩
  refine ⟨p,?_,?_,A,?_⟩
  · intro x
    rcases hs x with ⟨z,rfl⟩|⟨z,rfl⟩
    · rw [hl,hr,Equiv.symm_apply_apply]
    · rw [hr,hl,Equiv.apply_symm_apply]
  · intro x
    rcases hs x with ⟨z,rfl⟩|⟨z,rfl⟩
    · rw [hl]; exact h z
    · rw [hr]
      simpa using (h (f.symm z)).symm
  · intro x
    rcases hs x with ⟨z,rfl⟩|⟨z,rfl⟩
    · rw [hl]
      simp [z.property,mem_compl.mp (f z).property]
    · rw [hr]
      simp [mem_compl.mp z.property,(f.symm z).property]

theorem strict (hh : 0 < Fintype.card V) (hn : Fintype.card V ≤ 8*mult G)
    (hz : low G = ∅) : gamma G < 4*mult G := by
  by_contra! hf
  have h0 := twice_gamma G
  rw [hz,card_empty] at h0
  obtain ⟨A,hA⟩ := max_exists G
  have h1 : dominates G A := by simpa [hz] using max_dominates G hA
  have h2 : dominates G Aᶜ := by simpa [hz] using max_dominates G (max_compl G hA)
  obtain ⟨f,hf'⟩ := Cross.perfect G h1 h2 (by omega)
  obtain ⟨M⟩ := of_cross G f hf'
  have he := eight G M hn (high_only G hz)
  omega

end
end WoW389.Anchor

namespace WoW389
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem four_all_high (hn : 2 < Fintype.card V) (hq : quart G = 4) (hz : low G = ∅) :
    gamma G + 1 ≤ mult G * (quart G + (low G).card) := by
  have he := quart_range G hn
  rw [hz,card_empty,hq] at he ⊢
  have := Anchor.strict G (by omega) (by omega) hz
  omega

theorem four_many (hn : 2 < Fintype.card V) (hq : quart G = 4) (hm : 3 ≤ mult G) :
    gamma G + 1 ≤ mult G * (quart G + (low G).card) := by
  refine Nat.lt_of_not_ge fun hf => ?_
  have hz := (tight4 G hn hq hm hf).1
  exact (Nat.not_succ_le_self _)
    ((four_all_high G hn hq hz).trans hf)

#print axioms Anchor.eight
#print axioms Anchor.strict
#print axioms four_all_high
#print axioms four_many
end WoW389
