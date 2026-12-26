import TypeDP389
import StarNum389

/-! Kernel evaluation of the closed-neighbourhood bounds for degrees 5 through 11. -/
open Finset
namespace WoW389.Lottery.DP
noncomputable section
open Pri.Arith

def fee (d : ℕ) := if d=5 then 6100 else if d=6 then 2000 else 0
def rate (d : ℕ) : ℝ := (fee d:ℝ)/P

def compare (d j e u v : ℕ) : Bool :=
  decide (0 < u ∧ 0 < v ∧
    (P*u+a*v)*full d + L*a*starNum d j ≤
    ((P+a)*Z + fee d*e*L)*full d + L*P*outer d)

def trial (d x y r s : ℕ) : Bool :=
  if x+y+r+s>d ∨ x+r+2*s=0 ∨ (x+r+2*s)%2≠0 ∨ (d≤6 ∧ x+y=0) then true
  else
    let q := d-(x+y+r+s)
    compare d (x+y) ((x+r+2*s)/2)
      (tariff 0 0 (basic x r s y q)) (tariff 1 0 (atten x r s y q))

def roots (d : ℕ) : Bool :=
  allBelow (fun x => allBelow (fun y => allBelow (fun r =>
    allBelow (trial d x y r) (d+1)) (d+1)) (3-x)) 3

set_option maxRecDepth 4000
set_option maxHeartbeats 8000000

theorem audited : allBelow (fun z => roots (z+5)) 7 = true := by decide +kernel

theorem compare_ok {d j e u v : ℕ} (hj : j ≤ d) (hc : compare d j e u v = true) :
    0 < u ∧ 0 < v ∧
      shift u + p*shift v ≤ bin p d (due 0) - p*starMean d j + rate d*e := by
  rw [compare,decide_eq_true_eq] at hc
  refine ⟨hc.1,hc.2.1,?_⟩
  have h := Nat.cast_le (α := ℝ) |>.mpr hc.2.2
  push_cast at h
  rw [star_cast hj,outer_cast] at h
  have he : (a:ℝ) = p*P := by norm_num [p,P,a]
  rw [he] at h
  have ht : 0 < (L:ℝ) := by norm_num [L]
  have hp := Ppos
  unfold shift rate
  field_simp
  apply le_of_mul_le_mul_left _ (full_pos d)
  linarith only [h]

theorem audit {d j e c b : ℕ} (h1 : 5 ≤ d) (h2 : d ≤ 11) (he : 0 < e)
    (hj : j ≤ 2) (hk : d ≤ 6 → 1 ≤ j)
    (h : ∃ x r s y w : ℕ, d=x+r+s+y+w ∧ j=x+y ∧ 2*e=x+r+2*s ∧
      c=basic x r s y w ∧ b=atten x r s y w) :
    compare d j e (tariff 0 0 c) (tariff 1 0 b) = true := by
  obtain ⟨x,r,s,y,w,hd,hxy,heq,rfl,rfl⟩ := h
  have hz := all_ok audited (d-5) (by omega)
  rw [Nat.sub_add_cancel h1,roots] at hz
  have hi := all_ok (all_ok (all_ok (all_ok hz x (by omega)) y (by omega))
    r (by omega)) s (by omega)
  rw [trial,ite_eq_right (by omega)] at hi
  rw [hxy,show e = (x+r+2*s)/2 by omega,show w = d-(x+y+r+s) by omega]
  exact hi

#print axioms audit
end
end WoW389.Lottery.DP
