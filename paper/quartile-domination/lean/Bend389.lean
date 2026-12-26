import SplitNet389

/-! Curvature inequalities and the comparison of zero and one hits. -/
open Finset
namespace WoW389.Lottery
noncomputable section
open Pri.Arith

def bend (i k : ℕ) := due i k - 2*due i (k+1) + due i (k+2)
def upB (i k : ℕ) := B i k + B i (k+2)
def downB (i k : ℕ) := 2*B i (k+1)

theorem bend_cast (i k : ℕ) :
    S * bend i k = (upB i k:ℝ) - downB i k := by
  have := Spos
  simp only [bend,due,upB,downB,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

theorem testB : allBelow (fun i =>
    allBelow (fun k => decide (downB i (k+1) ≤ upB i (k+1))) 23 &&
    decide (722271 * downB i 0 + 1666374 * downB i 1 ≤
            722271 * upB i 0 + 1666374 * upB i 1)) 2 = true := by decide +kernel

theorem bend_nn {i k : ℕ} (hi : i ≤ 1) (hk : 1 ≤ k) : 0 ≤ bend i k := by
  by_cases e : k ≤ 23
  · have h := all_ok testB i (by omega)
    rw [Bool.and_eq_true] at h
    have ht := all_ok h.1 (k-1) (by omega)
    rw [Nat.sub_add_cancel hk,decide_eq_true_eq] at ht
    apply nonneg_of_mul_nonneg_right _ Spos
    rw [bend_cast]
    exact sub_nonneg.mpr (Nat.cast_le.mpr ht)
  · have h : ∀ t ≥ k, due i t = due i 23 := fun t ht => by
      rw [← due_clip i t,min_eq_right (by omega)]
    rw [bend,h k le_rfl,h _ (show k ≤ k+1 by omega),h _ (show k ≤ k+2 by omega)]
    linarith

theorem bend_zero {i : ℕ} (hi : i ≤ 1) : -(6*p/r) * bend i 1 ≤ bend i 0 := by
  have h := all_ok testB i (by omega)
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  have hh := Nat.cast_le (α := ℝ) |>.mpr h.2
  push_cast at hh
  apply le_of_mul_le_mul_left _ Spos
  rw [mul_left_comm,bend_cast,bend_cast]
  unfold r p
  linarith only [hh]

theorem testD : allBelow (fun k =>
    decide (B 1 k ≤ B 0 k ∧ B 0 (k+1) + B 1 k ≤ B 0 k + B 1 (k+1))) 24 = true := by
  decide +kernel

theorem diff_nn (k : ℕ) : 0 ≤ diff k := by
  have h := all_ok testD (min k 23) (by omega)
  rw [decide_eq_true_eq] at h
  unfold diff
  rw [← due_clip 0 k,← due_clip 1 k]
  exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr h.1) Spos.le)

theorem diff_anti : Antitone diff := by
  apply antitone_nat_of_succ_le
  intro k
  by_cases hk : k < 24
  · have h := all_ok testD k hk
    rw [decide_eq_true_eq] at h
    have hh := Nat.cast_le (α := ℝ) |>.mpr h.2
    push_cast at hh
    have := Spos
    unfold diff due
    field_simp
    linarith
  · unfold diff
    rw [← due_clip 0 (k+1),← due_clip 1 (k+1),← due_clip 0 k,← due_clip 1 k]
    rw [min_eq_right (by omega : 23 ≤ k+1),min_eq_right (by omega : 23 ≤ k)]

variable {V : Type} [DecidableEq V]

theorem hits_zero_erase {A : Finset V} {u : V} (hu : u ∈ A) (X : Finset V) :
    hits (A.erase u) X = 0 ↔ hits A X = 0 ∨ (hits A X = 1 ∧ u ∈ X) := by
  have h := hits_more (notMem_erase u A) X
  rw [insert_erase hu] at h
  split at h
  next he => simp [he,h]
  next he => simp [he,h]

theorem tilt_single [Fintype V] {H : Net V} (hs : simple H) {L : Lin V} (hl : coupled L H)
    {A : Finset V} {u : V} (hu : u ∈ A) (W : Finset V → ℝ)
    (wn : ∀ X, 0 ≤ W X) (wu : ∀ X, W (X.erase u) = W X)
    (hw : ∀ v ∈ nbr H u, ∀ X, W (X.erase v) = W X) :
    p * L (fun X => W X * ind (hits A X = 0)) ≤
      r * L (fun X => W X * ind (hits A X = 1 ∧ u ∈ X)) := by
  let f := fun X => W X * ind (hits (A.erase u) X = 0)
  have ha : ∀ X, f (X.erase u) = f X := by
    intro X
    have he : A.erase u ∩ X.erase u = A.erase u ∩ X := by ext; simp; tauto
    have e : hits (A.erase u) (X.erase u) = hits (A.erase u) X := congrArg Finset.card he
    simp only [f,wu,e]
  have hb : ∀ v ∈ nbr H u, ∀ X, f X ≤ f (X.erase v) := by
    intro v hv X
    simp only [f,hw v hv]
    refine mul_le_mul_of_nonneg_left (ind_le ?_) (wn X)
    exact fun h => Nat.eq_zero_of_le_zero ((card_le_card
      (inter_subset_inter (Subset.refl _) (erase_subset _ _))).trans h.le)
  have h := tilt hs hl u f ha hb
  have h1 : ∀ X, ind (u ∈ X)*f X = W X * ind (hits A X = 1 ∧ u ∈ X) := by
    intro X
    have he := hits_more (notMem_erase u A) X
    rw [insert_erase hu] at he
    by_cases hx : u ∈ X <;> simp [f,he,hx,ind]
  have h2 : ∀ X, f X = W X * ind (hits A X = 0) + W X * ind (hits A X = 1 ∧ u ∈ X) := by
    intro X
    unfold f
    rw [ind_congr (hits_zero_erase hu X)]
    by_cases he : hits A X = 0 <;> simp [he,ind]
  simp_rw [h1] at h
  rw [funext h2,add] at h
  unfold r
  linarith only [h]

#print axioms tilt_single
end
end WoW389.Lottery
