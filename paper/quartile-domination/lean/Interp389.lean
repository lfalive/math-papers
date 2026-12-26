import Plan389

/-! Finite verification of the credits interpolated between one and two edges. -/
open Finset SimpleGraph
namespace WoW389.Lottery
noncomputable section
open Pri.Arith

def line (d t : ℕ) := min P t * first d + (t-P)*(second d - first d)
def fine (n : ℕ) := 2300*n
def targetOK (d n t : ℕ) :=
  (5 ≤ d → d ≤ 6 → P ≤ t) ∧ P*credit d ≤ line d t + P*fine n

instance (d n t : ℕ) : Decidable (targetOK d n t) := by unfold targetOK; infer_instance

theorem line_mono (d : ℕ) {t s : ℕ} (h : t ≤ s) : line d t ≤ line d s :=
  Nat.add_le_add (Nat.mul_le_mul_right _ (min_le_min le_rfl h))
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h _))

theorem targetOK_mono {d n t s : ℕ} (h : targetOK d n t) (hs : t ≤ s) :
    targetOK d n s :=
  ⟨fun h1 h2 => (h.1 h1 h2).trans hs,h.2.trans (Nat.add_le_add_right (line_mono d hs) _)⟩

def testLine (d x y : ℕ) : Bool :=
  let z := (cap d - x*wt 3 - y*wt 4)/216972
  decide ((0 < x → wt d ≤ cap 3) → (0 < y → wt d ≤ cap 4) →
    x*wt 3 + y*wt 4 ≤ cap d →
    targetOK d (x+y) (aim d (d-3*x-4*y-z)))

def ready (d : ℕ) :=
  decide (cap d < 4*wt 3 ∧ cap d < 4*wt 4) &&
    allBelow (fun x => allBelow (testLine d x) 4) 4

set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

theorem ready_all : allBelow (fun i => ready (i+3)) 15 = true := by decide +kernel

theorem ready_ok {d x y u h : ℕ}
    (hd : 3 ≤ d ∧ d ≤ 17)
    (hx : 0 < x → wt d ≤ cap 3) (hy : 0 < y → wt d ≤ cap 4)
    (hu : x+y ≤ u ∧ x*wt 3 + y*wt 4 + (u-x-y)*216972 ≤ cap d)
    (hh : d ≤ h+u+2*x+3*y) : targetOK d (x+y) (aim d h) := by
  have he := all_ok ready_all (d-3) (by omega)
  rw [Nat.sub_add_cancel hd.1,ready,Bool.and_eq_true,decide_eq_true_eq] at he
  have cx : x < 4 := by
    by_contra! e
    have := Nat.mul_le_mul_right (wt 3) e
    omega
  have cy : y < 4 := by
    by_contra! e
    have := Nat.mul_le_mul_right (wt 4) e
    omega
  have h1 := all_ok (all_ok he.2 x cx) y cy
  unfold testLine at h1
  have h2 := of_decide_eq_true h1 hx hy (by omega)
  apply targetOK_mono h2
  apply aim_mono
  omega

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {F : Finset V} {x : V}

def smallN (F : Finset V) (x : V) := (tiny G F x 3).card + (tiny G F x 4).card

theorem target_ok (ht : tight G F) (hx : live G F x) :
    targetOK (G.degree x) (smallN G F x) (target G F x) :=
  ready_ok hx.2 (tiny_adj G ht hx 3) (tiny_adj G ht hx 4) (raw_cap G ht hx) (available G hx)

#print axioms target_ok
end
end WoW389.Lottery
