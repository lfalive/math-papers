import Bend389

/-! Six coordinates suffice to make the mean second difference nonnegative. -/
open Finset
namespace WoW389.Lottery
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]

omit [Fintype V] in
theorem one_hit {A T : Finset V} (ht : T ⊆ A) (X : Finset V) :
    ∑ u ∈ T, ind (hits A X = 1 ∧ u ∈ X) ≤ ind (hits A X = 1) := by
  by_cases h : hits A X = 1
  · rw [ind_true _ h,ind_sum]
    have he : (T.filter fun u => hits A X = 1 ∧ u ∈ X) ⊆ A ∩ X :=
      fun _ hu => mem_inter.mpr ⟨ht (mem_filter.mp hu).1,(mem_filter.mp hu).2.2⟩
    exact_mod_cast (card_le_card he).trans h.le
  · simp [h,ind]

theorem tilt_many {H : Net V} (hs : simple H) {L : Lin V} (hl : coupled L H)
    {A T : Finset V} (ht : T ⊆ A) (hc : 6 ≤ T.card) (W : Finset V → ℝ)
    (wn : ∀ X, 0 ≤ W X) (wu : ∀ u ∈ T, ∀ X, W (X.erase u) = W X)
    (hw : ∀ u ∈ T, ∀ v ∈ nbr H u, ∀ X, W (X.erase v) = W X) :
    (6*p/r) * L (fun X => W X * ind (hits A X = 0)) ≤
      L (fun X => W X * ind (hits A X = 1)) := by
  have hh := sum_le_sum (s := T) fun u hu => tilt_single hs hl (ht hu) W wn (wu u hu) (hw u hu)
  rw [sum_const,nsmul_eq_mul,← mul_sum,← sumE L T
    (fun u X => W X * ind (hits A X = 1 ∧ u ∈ X))] at hh
  have he : ∀ X, ∑ u ∈ T, W X * ind (hits A X = 1 ∧ u ∈ X) ≤ W X * ind (hits A X = 1) :=
    fun X => by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (one_hit ht X) (wn X)
  have h0 := hl.1 _ (fun X => mul_nonneg (wn X) (ind_nn (hits A X = 0)))
  have hn : (6:ℝ) ≤ T.card := by exact_mod_cast hc
  rw [div_mul_eq_mul_div,div_le_iff₀' r_ok]
  exact le_trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hn (mul_nonneg p_ok.1.le h0))
    (hh.trans (mul_le_mul_of_nonneg_left (hl.1.mono he) r_ok.le))

def flag (x y v : V) (X : Finset V) := ind (x ∈ X ∧ y ∈ X) * bend (Tree.mark X v) 1

omit [Fintype V] in
theorem fixed_flag {x y v u : V} (hx : x ≠ u) (hy : y ≠ u) (hv : v ≠ u)
    (X : Finset V) : flag x y v (X.erase u) = flag x y v X := by
  simp [flag,Tree.mark,hx,hy,hv]

def avoid (H : Net V) (x y v : V) := nbr H x ∪ nbr H y ∪ nbr H v

theorem bend_mean {x y v : V} {H : Net V} (hs : simple H) {L : Lin V} (hl : coupled L H)
    {A : Finset V} (hx : x ∉ A) (hy : y ∉ A) (hv : v ∉ A)
    (hc : 6 ≤ (A \ avoid H x y v).card) :
    0 ≤ L (fun X => ind (x ∈ X ∧ y ∈ X) * bend (Tree.mark X v) (hits A X)) := by
  let W := flag x y v
  have hm : ∀ X : Finset V, Tree.mark X v ≤ 1 := fun X => by unfold Tree.mark; split <;> omega
  have wn : ∀ X, 0 ≤ W X := fun X => mul_nonneg (ind_nn _) (bend_nn (hm X) le_rfl)
  have wu : ∀ u ∈ A \ avoid H x y v, ∀ X, W (X.erase u) = W X := by
    intro u hu
    have h := (mem_sdiff.mp hu).1
    exact fixed_flag (fun e => hx (e ▸ h)) (fun e => hy (e ▸ h)) (fun e => hv (e ▸ h))
  have hw : ∀ u ∈ A \ avoid H x y v, ∀ z ∈ nbr H u, ∀ X, W (X.erase z) = W X := by
    intro u hu z hz
    have h := (mem_sdiff.mp hu).2
    have hz' := nbr_symm.mp hz
    simp only [avoid,mem_union,not_or] at h
    apply fixed_flag
    · rintro rfl; exact h.1.1 hz'
    · rintro rfl; exact h.1.2 hz'
    · rintro rfl; exact h.2 hz'
  have ha := sub_nonneg.mpr (tilt_many hs hl sdiff_subset hc W wn wu hw)
  rw [← scale,← sub] at ha
  refine ha.trans (hl.1.mono ?_)
  intro X
  rcases (hits A X).eq_zero_or_pos with h|h
  · simp only [h,ind_true,ind_false _ (by decide : ¬(0:ℕ)=1),mul_zero,mul_one,W,flag]
    linarith only [mul_le_mul_of_nonneg_left (bend_zero (hm X)) (ind_nn (x ∈ X ∧ y ∈ X))]
  · by_cases h1 : hits A X = 1
    · simp [h1,ind,W,flag]
    · simp only [ind_false _ h1,ind_false _ h.ne',mul_zero,sub_zero]
      exact mul_nonneg (ind_nn _) (bend_nn (hm X) h)

#print axioms bend_mean
end
end WoW389.Lottery
