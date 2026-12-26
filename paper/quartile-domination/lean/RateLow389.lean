import Sixteen389

/-! Distinguishing each of the two small degrees in the interpolation cost. -/
open Finset SimpleGraph
namespace WoW389.Lottery
noncomputable section
open Pri.Arith

def leanFine (x y : ℕ) := 1012*x + 2219*y
def leanOK (d x y t : ℕ) := P*credit d ≤ line d t + P*leanFine x y
instance (d x y t : ℕ) : Decidable (leanOK d x y t) := by unfold leanOK; infer_instance

theorem leanOK_mono {d x y t s : ℕ} (h : leanOK d x y t) (hs : t ≤ s) :
    leanOK d x y s :=
  h.trans (Nat.add_le_add_right (line_mono d hs) _)

def leanTest (d x y : ℕ) : Bool :=
  let z := (cap d - x*wt 3 - y*wt 4)/216972
  decide ((0 < x → wt d ≤ cap 3) → (0 < y → wt d ≤ cap 4) →
    x*wt 3 + y*wt 4 ≤ cap d →
    leanOK d x y (aim d (d-3*x-4*y-z)))

def leanReady (d : ℕ) :=
  decide (cap d < 4*wt 3 ∧ cap d < 4*wt 4) &&
    allBelow (fun x => allBelow (leanTest d x) 4) 4

set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

theorem leanReady_all : allBelow (fun i => leanReady (i+3)) 15 = true := by decide +kernel

theorem leanReady_ok {d x y u h : ℕ}
    (hd : 3 ≤ d ∧ d ≤ 17)
    (hx : 0 < x → wt d ≤ cap 3) (hy : 0 < y → wt d ≤ cap 4)
    (hu : x+y ≤ u ∧ x*wt 3 + y*wt 4 + (u-x-y)*216972 ≤ cap d)
    (hh : d ≤ h+u+2*x+3*y) : leanOK d x y (aim d h) := by
  have he := all_ok leanReady_all (d-3) (by omega)
  rw [Nat.sub_add_cancel hd.1,leanReady,Bool.and_eq_true,decide_eq_true_eq] at he
  have cx : x < 4 := by
    by_contra! e
    have := Nat.mul_le_mul_right (wt 3) e
    omega
  have cy : y < 4 := by
    by_contra! e
    have := Nat.mul_le_mul_right (wt 4) e
    omega
  have h1 := all_ok (all_ok he.2 x cx) y cy
  unfold leanTest at h1
  have h2 := of_decide_eq_true h1 hx hy (by omega)
  apply leanOK_mono h2
  apply aim_mono
  omega

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {F : Finset V} {x : V}

def smallFine (F : Finset V) (x : V) := leanFine (tiny G F x 3).card (tiny G F x 4).card

theorem leanTarget (ht : tight G F) (hx : live G F x) :
    leanOK (G.degree x) (tiny G F x 3).card (tiny G F x 4).card (target G F x) :=
  leanReady_ok hx.2 (tiny_adj G ht hx 3) (tiny_adj G ht hx 4) (raw_cap G ht hx) (available G hx)

variable {T : Type} {B : Pool T} {D : T → Net V}

theorem Mixture.smaller_gain (h : Mixture G F B D) (ht : tight G F) (hx : live G F x) :
    tax (G.degree x) ≤ B.av (fun i => gain (G.degree x) (degree (D i) x)) +
      prob (smallFine G F x) := by
  have ht' : P*credit (G.degree x) ≤ line (G.degree x) (target G F x) + P*smallFine G F x :=
    leanTarget G ht hx
  have h1 := Nat.cast_le (α := ℝ) |>.mpr ht'
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,h.mean_value G hx] at h1
  have h2 : B.av (fun i => (benefit (G.degree x) (degree (D i) x):ℝ)) ≤
      B.av (fun i => (P:ℝ) * gain (G.degree x) (degree (D i) x)) :=
    B.le fun i hi => gain_floor hx.2 ((h.good i hi).1.2 x)
  rw [B.scale] at h2
  rw [← mul_add,mul_le_mul_iff_right₀ Ppos] at h1
  rw [tax,prob,div_le_iff₀ Ppos,add_mul,div_mul_cancel₀ _ Ppos.ne',mul_comm]
  exact h1.trans (add_le_add_left h2 _)

theorem leanFine_sum (ht : tight G F) :
    ∑ v ∈ active G F, smallFine G F v ≤ 3231 * mult G := by
  simp only [smallFine,leanFine,← mul_sum,sum_add_distrib]
  have h1 := tiny_sum G ht (show 3 ≤ 4 by decide)
  have h2 := tiny_sum G ht (show 4 ≤ 4 by decide)
  omega

def leanExtra (F : Finset V) (v : V) := overhead (G.degree v) +
  if live G F v then smallFine G F v else 0

theorem leanExtra_sum (ht : tight G F) : ∑ v, leanExtra G F v ≤ 21163 * mult G := by
  unfold leanExtra
  rw [sum_add_distrib,← sum_filter]
  refine (add_le_add (overhead_sum G) (leanFine_sum G ht)).trans ?_
  rw [← add_mul]

theorem leanExtra_total (ht : tight G F) :
    (P:ℝ) * ∑ v, prob (leanExtra G F v) ≤ 21163 * (mult G:ℝ) := by
  rw [mul_sum]
  simp_rw [prob,mul_div_cancel₀ _ Ppos.ne',← Nat.cast_sum]
  exact_mod_cast leanExtra_sum G ht

variable {R : Lin V} {L : T → Lin V}

theorem Mixture.cheaper_active (h : Mixture G F B D) (hr : coupled R ∅) (ht : tight G F)
    (hl : ∀ i ∈ B.s, coupled (L i) (D i)) (hx : live G F x) :
    B.av (fun i => score G (L i) F x) ≤ keep G R F x + prob (leanExtra G F x) := by
  have h1 : B.av (fun i => score G (L i) F x) ≤
      B.av (fun i => value p (G.degree x) - gain (G.degree x) (degree (D i) x) +
        DP.rate (G.degree x) * count (D i) (G.neighborFinset x)) :=
    B.le fun i hi => active_cost G (h.good i hi) (hl i hi) hx
      (fun hd he => h.high i hi _ hx ((target_ok G ht hx).1 hd he))
  rw [B.add,B.sub,B.const,B.scale] at h1
  have h2 := h.mean_overhead G ht hx
  have h3 := h.smaller_gain G ht hx
  simp only [keep,leanExtra,hx,↓reduceIte,direct G hr hx.1,prob,Nat.cast_add,add_div]
  unfold prob at h2 h3
  linarith only [h1,h2,h3]

theorem Mixture.cheaper_score (h : Mixture G F B D) (hr : coupled R ∅) (ht : tight G F)
    (hl : ∀ i ∈ B.s, coupled (L i) (D i)) (hm : 3 ≤ G.degree x) :
    B.av (fun i => score G (L i) F x) ≤ keep G R F x + prob (leanExtra G F x) := by
  by_cases hx : live G F x
  · exact h.cheaper_active G hr ht hl hx
  have h1 : B.av (fun i => score G (L i) F x) ≤ B.av (fun _ => score G R F x) :=
    B.le fun i hi => inactive G hr (h.good i hi) (hl i hi) x hm hx
  rw [B.const] at h1
  simp only [keep,hx,↓reduceIte,sub_zero]
  exact h1.trans (le_add_of_nonneg_right (by unfold prob; positivity))

#print axioms Mixture.cheaper_score
#print axioms leanExtra_total
end
end WoW389.Lottery
