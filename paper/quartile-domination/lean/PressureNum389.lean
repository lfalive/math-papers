import StarNum389

/-! Rational prices used in forcing, matching and interpolation. -/
open Finset
namespace WoW389.Lottery
noncomputable section
open Pri.Arith

def wt := digit 7 21697202219070255165029228003331430377475042465704735740522399056828206069480636843063853106071170533566000000000000000000000
def cap := digit 7 170557516847601632268157183715026771423953133488912348261123315100023108658910716489056407004031580228013000000000000000000000
def first := digit 7 356400040970004688000533600060360006780000755500083360009093000977600103170010616001053100098470008242000000000000000000000
def second := digit 7 755800086710009898001123600126720014185001574000172830018736001998800208750021165002051100184020014050000000000000000000000
def credit := digit 7 190000086550009898001123600126720014185001574000172830018736001998800208750020069001954200168000008600000000000000000000000

def benefit (d j : ℕ) := if j=0 then 0 else if j=1 then first d else second d
def tax (d : ℕ) : ℝ := (credit d:ℝ)/P
def scaleP := r*alpha/(2*P)
def raise (d : ℕ) := r*(alpha-bin p d diff) + tax d
def fall (d : ℕ) := r*(bin p (d-1) (mix p) - bin p (d-1) (shift (mix p))) - tax d

def alt (d k : ℕ) := comb a (d-1) (fun j => blend a (j+k))
def baseA (d : ℕ) := (P-a)*initial*P^d
def pressureTest (d : ℕ) : Bool :=
  decide (2*P*(baseA d + credit d*full d) ≤
      baseA d*cap d + 2*P*(P-a)*starNum d 0 ∧
    2*P*((P-a)*alt d 1 + credit d*full d) + baseA d*wt d ≤ 2*P*(P-a)*alt d 0 ∧
    216972 ≤ wt d ∧ wt d ≤ P ∧ first d ≤ second d ∧
    (d ≤ 4 → cap d < 433944)) &&
  allBelow (fun j => decide (benefit d j*full d + a*starNum d 0 ≤ a*starNum d j)) 3

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

theorem pressure_checked : allBelow (fun i => pressureTest (i+3)) 15 = true := by decide +kernel

theorem test_ok {d : ℕ} (hd : 3 ≤ d ∧ d ≤ 17) :
    (2*P*(baseA d + credit d*full d) ≤ baseA d*cap d + 2*P*(P-a)*starNum d 0 ∧
    2*P*((P-a)*alt d 1 + credit d*full d) + baseA d*wt d ≤ 2*P*(P-a)*alt d 0 ∧
    216972 ≤ wt d ∧ wt d ≤ P ∧ first d ≤ second d ∧ (d ≤ 4 → cap d < 433944)) ∧
    ∀ j ≤ 2, benefit d j*full d + a*starNum d 0 ≤ a*starNum d j := by
  have e := all_ok pressure_checked (d-3) (by omega)
  rw [Nat.sub_add_cancel hd.1,pressureTest,Bool.and_eq_true,decide_eq_true_eq] at e
  exact ⟨e.1,fun j hj => of_decide_eq_true (all_ok e.2 j (by omega))⟩

theorem alpha_pos : 0 < alpha := by norm_num [alpha,I,S]
theorem scaleP_pos : 0 < scaleP :=
  div_pos (mul_pos r_ok alpha_pos) (mul_pos (by norm_num) Ppos)

theorem prob_times : (a:ℝ) = p*P := by norm_num [p,P,a]

theorem alt_eq {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (alt d k:ℝ) = full d * bin p (d-1) (fun j => mix p (j+k)) := by
  have hz : a ≤ P := by decide
  rw [alt,comb_ok hz _ _ (fun j => blend_ok hz (j+k)),← p_cast,full,Nat.cast_mul,Nat.cast_pow]
  rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel hd,mul_comm _ (S:ℝ)]

theorem baseA_cast (d : ℕ) : (baseA d:ℝ) = (P:ℝ)*r*alpha*full d := by
  rw [baseA,full,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by decide : a ≤ P),
    prob_times,init_eq,r]
  ring

theorem gain_floor {d j : ℕ} (hd : 3 ≤ d ∧ d ≤ 17) (hj : j ≤ 2) :
    (benefit d j:ℝ) ≤ P*gain d j := by
  have hh := Nat.cast_le (α := ℝ) |>.mpr ((test_ok hd).2 j hj)
  push_cast at hh
  rw [prob_times] at hh
  apply le_of_mul_le_mul_left _ (full_pos d)
  rw [mul_left_comm,gain_cast (by omega : j ≤ d)]
  linarith only [hh]

theorem raise_le {d : ℕ} (hd : 3 ≤ d ∧ d ≤ 17) : raise d ≤ scaleP * cap d := by
  have hh := Nat.cast_le (α := ℝ) |>.mpr (test_ok hd).1.1
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by decide : a ≤ P),Nat.cast_ofNat] at hh
  rw [prob_times,baseA_cast,star_cast (Nat.zero_le d)] at hh
  simp only [starMean,iterate,Nat.sub_zero] at hh
  have := Ppos
  unfold raise tax scaleP
  field_simp
  apply le_of_mul_le_mul_left _ (mul_pos Ppos (full_pos d))
  unfold r at *
  linarith only [hh]

theorem fall_ge {d : ℕ} (hd : 3 ≤ d ∧ d ≤ 17) : scaleP * wt d ≤ fall d := by
  have hh := Nat.cast_le (α := ℝ) |>.mpr (test_ok hd).1.2.1
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by decide : a ≤ P),Nat.cast_ofNat] at hh
  rw [prob_times,baseA_cast,alt_eq (by omega : 1 ≤ d),alt_eq (by omega : 1 ≤ d)] at hh
  simp only [Nat.add_zero] at hh
  have := Ppos
  unfold fall tax scaleP shift
  field_simp
  apply le_of_mul_le_mul_left _ (mul_pos Ppos (full_pos d))
  unfold r at *
  linarith only [hh]

#print axioms raise_le
#print axioms fall_ge
#print axioms gain_floor
end
end WoW389.Lottery
