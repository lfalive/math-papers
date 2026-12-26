import TrimLow389

/-! Parametric bounds on the number of low-degree vertices in a counterexample. -/
open Finset SimpleGraph
namespace WoW389.Lottery
noncomputable section
open Pri.Arith

def tableSurplus (q z : ℕ) := table z (4*(q-2)) - P*q
def unitFee (q z : ℕ) := P + 3*up z (4*(q-2)+3) P

def capTest (q z k h : ℕ) : Prop :=
  z ≤ P ∧ 0 < k ∧ 0 < h ∧ k * tableSurplus q z + h * unitFee q z < P*k*h
instance (q z k h : ℕ) : Decidable (capTest q z k h) := by unfold capTest; infer_instance

theorem capTest.le {q z k h m a : ℕ} (ht : capTest q z k h) (hm : k ≤ m)
    (hu : P*(m*a) ≤ a*unitFee q z + m*tableSurplus q z) : a < h := by
  by_contra! ha
  have hm' := ht.2.1.trans_le hm
  have ha' := ht.2.2.1.trans_le ha
  have hx := Nat.mul_le_mul_right (h*unitFee q z) (Nat.mul_le_mul_right a hm)
  have hy := Nat.mul_le_mul_right (k*tableSurplus q z) (Nat.mul_le_mul_left m ha)
  have he := Nat.mul_lt_mul_of_pos_right ht.2.2.2 (Nat.mul_pos hm' ha')
  have hw := Nat.mul_le_mul_left (k*h) hu
  linarith only [hx,hy,he,hw]

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem from_test {q z k h : ℕ} (hn : 2 < Fintype.card V) (hf : fails G) (hq : quart G = q)
    (ht : capTest q z k h) (hm : k ≤ mult G) : (low G).card < h := by
  have hz := ht.1
  have hp := prob_ok hz
  let J := 4*(q-2)
  have h1 := (mul_le_mul_of_nonneg_left (iid G hp) Ppos.le).trans (degree_value G hz J)
  have h2 : (Fintype.card V:ℝ) ≤ 4 * (↑(low G).card:ℝ) + (J:ℝ)*mult G := by
    have hv := quart_range G hn
    rw [hq,mul_add,← mul_assoc] at hv
    exact_mod_cast hv
  have h3 : 0 ≤ (P:ℝ) * value (prob z) (J+3) := by
    have hx := raw_ok hz (J+3)
    have hh : 0 ≤ (deno (J+3):ℝ)*value (prob z) (J+3) := hx ▸ Nat.cast_nonneg _
    exact mul_nonneg Ppos.le (nonneg_of_mul_nonneg_right hh (deno_pos _))
  have h4 := mul_le_mul_of_nonneg_right h2 h3
  have h5 := mul_le_mul_of_nonneg_left (up_ok hz (J+3) P)
    (show (0:ℝ) ≤ 3 * (low G).card by positivity)
  have h6 : (P:ℝ) * gamma G ≤ (low G).card*(unitFee q z:ℝ) + mult G*(table z J:ℝ) := by
    change _ ≤ (low G).card*((↑(P+3*up z (J+3) P:ℕ)):ℝ) + _
    push_cast
    linarith only [h1,h4,h5]
  have h7 : P * gamma G ≤ (low G).card * unitFee q z + mult G * table z J := by
    exact_mod_cast h6
  have h8 : table z J ≤ tableSurplus q z + P*q := by unfold tableSurplus J; omega
  unfold fails at hf
  rw [hq,mul_add] at hf
  apply ht.le hm
  linarith only [Nat.mul_le_mul_left P hf,h7,Nat.mul_le_mul_left (mult G) h8]

set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

def lowLimits (q m a : ℕ) : Prop :=
  (q = 5 → (3 ≤ m → a < 3) ∧ (4 ≤ m → a < 2) ∧ (10 ≤ m → a < 1)) ∧
  (q = 6 → (3 ≤ m → a < 4) ∧ (4 ≤ m → a < 3) ∧ (5 ≤ m → a < 2)) ∧
  (q = 7 → (3 ≤ m → a < 4) ∧ (4 ≤ m → a < 3) ∧ (6 ≤ m → a < 2)) ∧
  (q = 8 → (3 ≤ m → a < 4) ∧ (4 ≤ m → a < 3) ∧ (6 ≤ m → a < 2)) ∧
  (q = 9 → (3 ≤ m → a < 4) ∧ (4 ≤ m → a < 3) ∧ (6 ≤ m → a < 2)) ∧
  (q = 10 → (3 ≤ m → a < 4) ∧ (4 ≤ m → a < 3) ∧ (6 ≤ m → a < 2)) ∧
  (q = 11 → (3 ≤ m → a < 3) ∧ (5 ≤ m → a < 2)) ∧
  (q = 12 → (3 ≤ m → a < 3) ∧ (4 ≤ m → a < 2)) ∧
  (q = 13 → (3 ≤ m → a < 2) ∧ (24 ≤ m → a < 1))

theorem caps5_3 : capTest 5 497500 3 3 := by decide +kernel
theorem caps5_4 : capTest 5 515000 4 2 := by decide +kernel
theorem caps5_10 : capTest 5 532500 10 1 := by decide +kernel
theorem caps6_3 : capTest 6 445000 3 4 := by decide +kernel
theorem caps6_4 : capTest 6 460000 4 3 := by decide +kernel
theorem caps6_5 : capTest 6 470000 5 2 := by decide +kernel
theorem caps7_3 : capTest 7 412500 3 4 := by decide +kernel
theorem caps7_4 : capTest 7 425000 4 3 := by decide +kernel
theorem caps7_6 : capTest 7 435000 6 2 := by decide +kernel
theorem caps8_3 : capTest 8 385000 3 4 := by decide +kernel
theorem caps8_4 : capTest 8 395000 4 3 := by decide +kernel
theorem caps8_6 : capTest 8 405000 6 2 := by decide +kernel
theorem caps9_3 : capTest 9 362500 3 4 := by decide +kernel
theorem caps9_4 : capTest 9 372500 4 3 := by decide +kernel
theorem caps9_6 : capTest 9 380000 6 2 := by decide +kernel
theorem caps10_3 : capTest 10 345000 3 4 := by decide +kernel
theorem caps10_4 : capTest 10 352500 4 3 := by decide +kernel
theorem caps10_6 : capTest 10 357500 6 2 := by decide +kernel
theorem caps11_3 : capTest 11 332500 3 3 := by decide +kernel
theorem caps11_5 : capTest 11 340000 5 2 := by decide +kernel
theorem caps12_3 : capTest 12 317500 3 3 := by decide +kernel
theorem caps12_4 : capTest 12 322500 4 2 := by decide +kernel
theorem caps13_3 : capTest 13 307500 3 2 := by decide +kernel
theorem caps13_24 : capTest 13 315000 24 1 := by decide +kernel

theorem low_range (hn : 2 < Fintype.card V) (hf : fails G) :
    lowLimits (quart G) (mult G) (low G).card := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro hq
    exact ⟨from_test G hn hf hq caps5_3,
      from_test G hn hf hq caps5_4,
      from_test G hn hf hq caps5_10⟩
  · intro hq
    exact ⟨from_test G hn hf hq caps6_3,
      from_test G hn hf hq caps6_4,
      from_test G hn hf hq caps6_5⟩
  · intro hq
    exact ⟨from_test G hn hf hq caps7_3,
      from_test G hn hf hq caps7_4,
      from_test G hn hf hq caps7_6⟩
  · intro hq
    exact ⟨from_test G hn hf hq caps8_3,
      from_test G hn hf hq caps8_4,
      from_test G hn hf hq caps8_6⟩
  · intro hq
    exact ⟨from_test G hn hf hq caps9_3,
      from_test G hn hf hq caps9_4,
      from_test G hn hf hq caps9_6⟩
  · intro hq
    exact ⟨from_test G hn hf hq caps10_3,
      from_test G hn hf hq caps10_4,
      from_test G hn hf hq caps10_6⟩
  · intro hq
    exact ⟨from_test G hn hf hq caps11_3,
      from_test G hn hf hq caps11_5⟩
  · intro hq
    exact ⟨from_test G hn hf hq caps12_3,
      from_test G hn hf hq caps12_4⟩
  · intro hq
    exact ⟨from_test G hn hf hq caps13_3,
      from_test G hn hf hq caps13_24⟩

#print axioms low_range
end
end WoW389.Lottery

/-! An order bound accounting for the product of the low count with m-1. -/
open Finset SimpleGraph
namespace WoW389.Lottery
noncomputable section

def lineOK (q s l J t T : ℕ) :=
  s*t + 1000*T < 1000*P*q + 1000*J*t ∧ l*t ≤ 1000*P
instance (q s l J t T : ℕ) : Decidable (lineOK q s l J t T) := by unfold lineOK; infer_instance

theorem lineOK.apply {q s l J t T n m a : ℕ} (h : lineOK q s l J t T) (hm : 1 ≤ m)
    (hb : P*(m*(q+a)) + (a+J*m)*t ≤ a*P + n*t + m*T) :
    s*m + 1000*a + l*((m-1)*a) < 1000*n := by
  by_contra! hc
  have h1 := Nat.mul_lt_mul_of_pos_right h.1 (show 0 < m from hm)
  have h2 := Nat.mul_le_mul_right ((m-1)*a) h.2
  have h3 := Nat.mul_le_mul_left t hc
  have h4 := Nat.mul_le_mul_left 1000 hb
  have h6 : 1000*P*((m-1)*a + a) = 1000*P*(m*a) := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hm]
  linarith only [h1,h2,h3,h4,h6]

def gateOK (q s l z J : ℕ) :=
  z ≤ P ∧ table z J < P*q ∧ lineOK q s l J (up z (J+3) P) (table z J)
instance (q s l z J : ℕ) : Decidable (gateOK q s l z J) := by unfold gateOK; infer_instance

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem gateOK.apply {q s l z J : ℕ} (h : gateOK q s l z J) (hm : 1 ≤ mult G)
    (hf : fails G) (hq : quart G = q) :
    s * mult G + 1000*(low G).card + l*((mult G-1)*(low G).card) < 1000*Fintype.card V := by
  have hp := prob_ok h.1
  have hu := (mul_le_mul_of_nonneg_left (iid G hp) Ppos.le).trans (degree_value G h.1 J)
  have hv : 0 ≤ (P:ℝ) * value (prob z) (J+3) := by
    have hx := raw_ok h.1 (J+3)
    have hh : 0 ≤ (deno (J+3):ℝ)*value (prob z) (J+3) := hx ▸ Nat.cast_nonneg _
    exact mul_nonneg Ppos.le (nonneg_of_mul_nonneg_right hh (deno_pos _))
  unfold fails at hf
  rw [hq] at hf
  have hn : 0 ≤ (Fintype.card V:ℝ)-(low G).card-J*mult G := by
    by_contra! hh
    have he : (P:ℝ) * gamma G ≤ (low G).card*(P:ℝ) + mult G*(table z J:ℝ) := by
      linarith only [hu,mul_nonpos_of_nonpos_of_nonneg hh.le hv]
    have he' : P * gamma G ≤ (low G).card*P + mult G*table z J := by exact_mod_cast he
    have ha : (low G).card ≤ mult G*(low G).card := by
      simpa only [one_mul] using Nat.mul_le_mul_right (low G).card hm
    linarith only [he',Nat.mul_le_mul_left P ha,Nat.mul_le_mul_left P hf,
      Nat.mul_lt_mul_of_pos_left h.2.1 (show 0 < mult G from hm)]
  have ht := mul_le_mul_of_nonneg_left (up_ok h.1 (J+3) P) hn
  have hq' := Nat.cast_le (α := ℝ) |>.mpr (Nat.mul_le_mul_left P hf)
  push_cast at hq'
  apply h.2.2.apply hm
  have hr : (P:ℝ)*(mult G*((q:ℝ)+(low G).card)) +
      ((low G).card+(J:ℝ)*mult G)*(up z (J+3) P:ℝ) ≤
      (low G).card*(P:ℝ) + Fintype.card V*(up z (J+3) P:ℝ) + mult G*(table z J:ℝ) := by
    linarith only [hu,ht,hq']
  exact_mod_cast hr

set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

def cutoff : ℕ → ℕ
  | 5 => 9868
  | 6 => 12631
  | 7 => 15659
  | 8 => 18955
  | 9 => 22519
  | 10 => 26350
  | 11 => 30447
  | 12 => 34812
  | 13 => 39443
  | 14 => 44677
  | 15 => 50338
  | _ => 0

def lowCost : ℕ → ℕ
  | 5 => 2621
  | 6 => 2893
  | 7 => 3177
  | 8 => 3437
  | 9 => 3712
  | 10 => 3973
  | 11 => 4246
  | 12 => 4503
  | 13 => 4771
  | 14 => 5646
  | 15 => 5672
  | _ => 0

theorem ceil5 : gateOK 5 (cutoff 5) (lowCost 5) 572500 9 := by decide +kernel
theorem ceil6 : gateOK 6 (cutoff 6) (lowCost 6) 528000 12 := by decide +kernel
theorem ceil7 : gateOK 7 (cutoff 7) (lowCost 7) 484500 15 := by decide +kernel
theorem ceil8 : gateOK 8 (cutoff 8) (lowCost 8) 450500 18 := by decide +kernel
theorem ceil9 : gateOK 9 (cutoff 9) (lowCost 9) 420000 22 := by decide +kernel
theorem ceil10 : gateOK 10 (cutoff 10) (lowCost 10) 394000 26 := by decide +kernel
theorem ceil11 : gateOK 11 (cutoff 11) (lowCost 11) 369500 30 := by decide +kernel
theorem ceil12 : gateOK 12 (cutoff 12) (lowCost 12) 349000 34 := by decide +kernel
theorem ceil13 : gateOK 13 (cutoff 13) (lowCost 13) 330000 39 := by decide +kernel

theorem order_range (hc : G.Connected) (hn : 2 < Fintype.card V)
    (hf : fails G) (hl : 5 ≤ quart G) (hu : quart G ≤ 15) :
    cutoff (quart G)*mult G + 1000*(low G).card +
      lowCost (quart G)*((mult G-1)*(low G).card) < 1000*Fintype.card V := by
  have hm : 1 ≤ mult G := by have := mult_ge G hc hn; omega
  generalize hq : quart G = q at hl hu ⊢
  interval_cases q
  · exact gateOK.apply G ceil5 hm hf hq
  · exact gateOK.apply G ceil6 hm hf hq
  · exact gateOK.apply G ceil7 hm hf hq
  · exact gateOK.apply G ceil8 hm hf hq
  · exact gateOK.apply G ceil9 hm hf hq
  · exact gateOK.apply G ceil10 hm hf hq
  · exact gateOK.apply G ceil11 hm hf hq
  · exact gateOK.apply G ceil12 hm hf hq
  · exact gateOK.apply G ceil13 hm hf hq
  · unfold fails at hf
    rw [hq] at hf
    have h := (Nat.mul_le_mul_left P hf)
    apply lineOK.apply (q := 14) (s := cutoff 14) (l := lowCost 14) (J := 0) (t := 177102) (T := 6087601) (by decide +kernel) hm
    simpa only [zero_mul,add_zero] using (Nat.add_le_add_right h _).trans (on_schedule G plan14)
  · unfold fails at hf
    rw [hq] at hf
    have h := (Nat.mul_le_mul_left P hf)
    apply lineOK.apply (q := 15) (s := cutoff 15) (l := lowCost 15) (J := 0) (t := 176297) (T := 6125526) (by decide +kernel) hm
    simpa only [zero_mul,add_zero] using (Nat.add_le_add_right h _).trans (on_schedule G plan15)

#print axioms order_range
end
end WoW389.Lottery
