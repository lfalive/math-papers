import TrimLow389
import QuotaMix389
import Rows108_389
import Rows101_389
import Rows102_389
import Rows103_389
import Rows147_389

/-! Degree and order restrictions at the two largest open quartile degrees. -/
open Finset SimpleGraph
namespace WoW389
open Quotas

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem stronger56 (hn : Fintype.card V ≤ 56 * mult G) (hd : ∀ v, 3 ≤ G.degree v) :
    1000000 * gamma G ≤ 15997117 * mult G := by
  have ha : low G = ∅ := by
    refine eq_empty_of_forall_notMem fun v hv => ?_
    have h1 := (mem_filter.mp hv).2
    have h2 := hd v
    omega
  have h := Lottery.on_schedule G Lottery.plan16
  rw [ha,card_empty,Lottery.P] at h
  omega

#print axioms stronger56

theorem has_root (hn : 2 < Fintype.card V)
    (hu : (low G).card + (quart G-3)*mult G < (Fintype.card V + 3)/4) :
    ∃ z, G.degree z = 3 := by
  by_contra! he
  let F := fun d => (univ : Finset V).filter fun v => G.degree v = d
  have h : (univ.filter fun v => G.degree v ≤ quart G) ⊆
      low G ∪ (Icc 4 (quart G)).biUnion F := by
    intro v hv
    obtain ⟨_,hv⟩ := mem_filter.mp hv
    by_cases h2 : G.degree v ≤ 2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h2⟩)
    · have := he v
      exact mem_union_right _ (mem_biUnion.mpr ⟨G.degree v,mem_Icc.mpr ⟨by omega,hv⟩,
          mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  have b : ((Icc 4 (quart G)).biUnion F).card ≤ (quart G-3)*mult G := by
    refine le_trans card_biUnion_le ?_
    calc
      _ ≤ ∑ _d ∈ Icc 4 (quart G), mult G := sum_le_sum fun d _ => freq_le G d
      _ = _ := by rw [sum_const,smul_eq_mul,Nat.card_Icc]; congr 1
  exact hu.not_ge ((quart_count G hn).trans ((card_le_card h).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left b _))))

theorem fifteen_range (hc : G.Connected) (hn : 2 < Fintype.card V) (hf : fails G)
    (hq : quart G = 15) :
    (low G).card = 0 ∧ 50338 * mult G < 1000 * Fintype.card V ∧
    Fintype.card V ≤ 52 * mult G ∧ (mult G = 2 → 103 ≤ Fintype.card V) ∧
    (mult G = 3 → 152 ≤ Fintype.card V) := by
  obtain ⟨ht,he⟩ := Lottery.fifteen_split G hc hn hf hq
  have hu := quart_range G hn
  unfold fails at hf
  rw [hq] at hf hu
  have ha : (low G).card = 0 := by
    rcases he with he|⟨hm,ha,hn'⟩
    · exact he
    obtain ⟨z,hz⟩ := has_root G hn (by rw [hq,hm,ha,hn']; decide)
    have h : gamma G < 32 := test108.bound G hn' hm ha hz all108 money108
    rw [hm,ha] at hf
    omega
  rw [ha] at hf hu
  refine ⟨ha,by omega,by omega,?_,by omega⟩
  intro hm
  rw [hm] at hf
  obtain ⟨z,hz⟩ := has_root G hn (by rw [hq,hm,ha]; omega)
  by_contra! hh
  rcases (show Fintype.card V = 101 ∨ Fintype.card V = 102 by omega) with h|h
  · have : gamma G < 30 := test101.bound G h hm ha hz all101 money101
    omega
  · have : gamma G < 30 := test102.bound G h hm ha hz all102 money102
    omega

theorem fifteen_with_low (hc : G.Connected) (hn : 2 < Fintype.card V)
    (hq : quart G = 15) (ha : (low G).card ≠ 0) :
    gamma G + 1 ≤ mult G * (quart G + (low G).card) :=
  Nat.lt_of_not_ge fun hf => ha (fifteen_range G hc hn hf hq).1

theorem fourteen_range (hc : G.Connected) (hn : 2 < Fintype.card V) (hf : fails G)
    (hq : quart G = 14) :
    44677 * mult G + 1000 * (low G).card < 1000 * Fintype.card V ∧
    (low G).card ≤ 2 ∧ (3 ≤ mult G → (low G).card ≤ 1) ∧
    (4 ≤ mult G → (low G).card = 0) ∧
    (mult G = 2 → (low G).card = 2 → Fintype.card V = 104) ∧
    (mult G = 3 → (low G).card = 1 → Fintype.card V = 148) := by
  obtain ⟨ht,h1,h2,h3⟩ := Lottery.fourteen G hc hn hf hq
  have hu := quart_range G hn
  unfold fails at hf
  rw [hq] at hf hu
  have h := Lottery.on_schedule G Lottery.plan14
  rw [Lottery.P] at h
  refine ⟨ht,h1,h2,h3,?_,?_⟩
  · intro hm ha
    rw [hm,ha] at hf
    by_contra! hh
    have h' : Fintype.card V = 103 := by omega
    obtain ⟨z,hz⟩ := has_root G hn (by rw [hq,hm,ha,h']; decide)
    have : gamma G < 32 := test103.bound G h' hm ha hz all103 money103
    omega
  · intro hm ha
    rw [hm,ha] at hf
    by_contra! hh
    have h' : Fintype.card V = 147 := by omega
    obtain ⟨z,hz⟩ := has_root G hn (by rw [hq,hm,ha,h']; decide)
    have : gamma G < 45 := test147.bound G h' hm ha hz all147 money147
    omega

#print axioms fifteen_range
#print axioms fifteen_with_low
#print axioms fourteen_range
end WoW389

/-! The degree multiplicities in a fifteenth-degree counterexample.
The missing price of every unfilled degree slot is retained. -/
open Finset SimpleGraph
namespace WoW389
open Lottery Pri.Arith

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def margin15 (d : ℕ) := Lottery.budget d - 176297

def missing15 := ∑ d ∈ Ico 3 53, (mult G - freq G d) * margin15 d
def used15 := ∑ d ∈ Ico 3 53, freq G d * margin15 d

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem price15 : (∑ d ∈ Ico 3 53, margin15 d) = 6104363 := by
  rw [sum_Ico_eq_sum_range,← acc_eq]
  decide +kernel

omit [DecidableEq V] in
theorem balance15 : used15 G + missing15 G = mult G * 6104363 := by
  rw [used15,missing15,← sum_add_distrib,← price15,mul_sum]
  apply sum_congr rfl
  intro d _
  rw [← add_mul,Nat.add_sub_of_le (freq_le G d)]

theorem margin15_covers (d : ℕ) (hd : 3 ≤ d) :
    Lottery.budget d ≤ 176297 + ∑ j ∈ Ico 3 53, if d=j then margin15 j else 0 := by
  by_cases he : d < 53
  · rw [sum_ite_eq,ite_eq_left (mem_Ico.mpr ⟨hd,he⟩)]
    unfold margin15
    omega
  refine le_trans ?_ (Nat.le_add_right _ _)
  by_cases hb : 58 ≤ d
  · rw [budget_high hb]
    exact plan15.1
  have hh := of_decide_eq_true (all_ok plan15.2.2.1 (d-3) (by omega))
  rw [Nat.sub_add_cancel hd] at hh
  exact hh.2 (by omega)

theorem used15_bound (hd : ∀ v, 3 ≤ G.degree v) :
    1000000 * gamma G ≤ Fintype.card V * 176297 + used15 G + 21163 * mult G := by
  have h : (P:ℝ) * ∑ v, protectedPrice (G.degree v) ≤
      ∑ v, (Lottery.budget (G.degree v):ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [protectedPrice,ite_eq_right (by have := hd v; omega)]
    exact budget_le (hd v)
  have h1 : P * gamma G ≤ (∑ v, Lottery.budget (G.degree v)) + 21163 * mult G := by
    have he := (universal_pairs G rounding).trans (add_le_add h le_rfl)
    exact_mod_cast he
  have h2 := sum_le_sum (s := univ) (fun v _ => margin15_covers _ (hd v))
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,sum_comm] at h2
  have he (j : ℕ) : (∑ v, if G.degree v=j then margin15 j else 0) =
      freq G j * margin15 j := by rw [← sum_filter,sum_const,smul_eq_mul]; rfl
  simp_rw [he] at h2
  exact h1.trans (Nat.add_le_add_right h2 _)

theorem quart_without (hn : 2 < Fintype.card V) (hq : quart G = 15)
    {d : ℕ} (hd : 3 ≤ d ∧ d ≤ 15) :
    Fintype.card V ≤ 4*((low G).card + freq G d + 12*mult G) := by
  let F := fun j => (univ : Finset V).filter fun v => G.degree v = j
  let D := (Icc 3 15).erase d
  have h : (univ.filter fun v => G.degree v ≤ quart G) ⊆
      low G ∪ F d ∪ D.biUnion F := by
    intro v hv
    obtain ⟨_,hv⟩ := mem_filter.mp hv
    by_cases h2 : G.degree v ≤ 2
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h2⟩))
    by_cases h3 : G.degree v = d
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h3⟩))
    exact mem_union_right _ (mem_biUnion.mpr ⟨G.degree v,
      mem_erase.mpr ⟨h3,mem_Icc.mpr ⟨by omega,by omega⟩⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  have b : (D.biUnion F).card ≤ 12*mult G := by
    refine le_trans card_biUnion_le ?_
    calc
      _ ≤ ∑ _j ∈ D, mult G := sum_le_sum fun j _ => freq_le G j
      _ = _ := by
        unfold D
        rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_Icc.mpr hd),Nat.card_Icc]
  have he := (quart_count G hn).trans ((card_le_card h).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) b)))
  change _ ≤ (low G).card + freq G d + 12*mult G at he
  omega

theorem fifteen_gap (hc : G.Connected) (hn : 2 < Fintype.card V)
    (hf : fails G) (hq : quart G = 15) :
    176297*(52*mult G-Fintype.card V) + missing15 G ≤ 292970*mult G ∧
    796*mult G < 1000*freq G 3 := by
  obtain ⟨ha,_,hu,_⟩ := fifteen_range G hc hn hf hq
  have h := used15_bound G (high_only G (card_eq_zero.mp ha))
  have hb := balance15 G
  have ht := quart_without G hn hq (d := 3) (by decide)
  have hm := mult_ge G hc hn
  unfold fails at hf
  rw [hq,ha] at hf
  have hw : (mult G - freq G 3)*margin15 3 ≤ missing15 G := by
    exact single_le_sum (f := fun d => (mult G-freq G d)*margin15 d)
      (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨by decide,by decide⟩)
  rw [show margin15 3 = 733222 by decide +kernel] at hw
  omega

#print axioms used15_bound
#print axioms fifteen_gap

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem filled15 (hc : G.Connected) (hn : 2 < Fintype.card V)
    (hf : fails G) (hq : quart G = 15) (d : ℕ) (hd : 3 ≤ d ∧ d ≤ 15)
    (small : mult G ≤ 2 ∨ (mult G ≤ 3 ∧ d ≤ 14) ∨ (mult G ≤ 4 ∧ d ≤ 7)) :
    freq G d = mult G := by
  have h1 := (fifteen_range G hc hn hf hq).1
  have h2 := (fifteen_gap G hc hn hf hq).1
  have h3 := quart_without G hn hq hd
  have h4 := freq_le G d
  by_contra! he
  have hw : (mult G - freq G d)*margin15 d ≤ missing15 G := by
    exact single_le_sum (f := fun j => (mult G-freq G j)*margin15 j)
      (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨hd.1,by omega⟩)
  have hm : margin15 d ≤ missing15 G := by
    have h : 1 ≤ mult G - freq G d := by omega
    simpa only [one_mul] using (Nat.mul_le_mul_right (margin15 d) h).trans hw
  rcases small with h|⟨h,e⟩|⟨h,e⟩
  · omega
  · have hu : allBelow (fun j => decide (177388 ≤ margin15 (j+3))) 12 = true := by decide +kernel
    have hl := of_decide_eq_true (all_ok hu (d-3) (by omega))
    rw [Nat.sub_add_cancel hd.1] at hl
    omega
  · have hu : allBelow (fun j => decide (472661 ≤ margin15 (j+3))) 5 = true := by decide +kernel
    have hl := of_decide_eq_true (all_ok hu (d-3) (by omega))
    rw [Nat.sub_add_cancel hd.1] at hl
    omega

#print axioms filled15
end WoW389
