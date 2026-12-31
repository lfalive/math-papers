import TrSwap

namespace ThreeWindows
namespace Swap
open Finset
noncomputable section

variable {s : Finset ℕ} {q : ℕ → ℕ → ℝ} {w : ℕ → ℝ} {k : ℕ} {L : ℝ}

theorem reduce (hs : ∀ x y, q x y = q y x) (hd : ∀ x, q x x = 0)
    (hq : ∀ x y, 0 ≤ q x y) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ L) :
    ∃ v : ℕ → ℝ, (∀ i ∈ s, 0 ≤ v i ∧ v i ≤ L) ∧
      (∑ i ∈ s, v i) = ∑ i ∈ s, w i ∧ bill s q v v ≤ bill s q w w ∧
      (active s v L).card ≤ 1 := by
  suffices aux : ∀ m : ℕ, ∀ u : ℕ → ℝ, (active s u L).card ≤ m →
      (∀ i ∈ s, 0 ≤ u i ∧ u i ≤ L) →
      ∃ v : ℕ → ℝ, (∀ i ∈ s, 0 ≤ v i ∧ v i ≤ L) ∧
        (∑ i ∈ s, v i) = ∑ i ∈ s, u i ∧ bill s q v v ≤ bill s q u u ∧
        (active s v L).card ≤ 1 from aux _ w le_rfl hw
  intro m
  induction m with
  | zero =>
    intro u hm hu
    exact ⟨u,hu,rfl,le_rfl,by omega⟩
  | succ m ih =>
    intro u hm hu
    by_cases h : (active s u L).card ≤ 1
    · exact ⟨u,hu,rfl,le_rfl,h⟩
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (lt_of_not_ge h)
    have step := match le_total (rate s q u a) (rate s q u b) with
      | .inl h => improve hs hd hq hu ha hb hab h
      | .inr h => improve hs hd hq hu hb ha hab.symm h
    obtain ⟨v,hv,hvu,hcost,hlt⟩ := step
    obtain ⟨z,hz,hzv,hfinal,hr⟩ := ih v (by omega) hv
    exact ⟨z,hz,hzv.trans hvu,hfinal.trans hcost,hr⟩

theorem integral (hl : 0 < L) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ L)
    (ht : ∑ i ∈ s, w i = (k:ℝ)*L) (hm : (active s w L).card ≤ 1) :
    ∃ A ⊆ s, A.card = k ∧ ∀ i ∈ s, w i = if i ∈ A then L else 0 := by
  let A := s.filter fun i => w i = L
  let r := active s w L
  have hr : r ⊆ s := filter_subset ..
  have eq (i) (hi : i ∈ s) :
      w i = (if i ∈ A then L else 0) + (if i ∈ r then w i else 0) := by
    by_cases h : w i = L
    · simp [A,r,active,hi,h]
    rcases (hw i hi).1.eq_or_lt with h0|h0
    · simp [A,r,active,hi,h0.symm]
    simp [A,r,active,hi,h,h0,lt_of_le_of_ne (hw i hi).2 h]
  have sumid : (k:ℝ)*L = (A.card:ℝ)*L + ∑ i ∈ r, w i := by
    rw [←ht,sum_congr rfl eq,sum_add_distrib,←sum_filter,←sum_filter]
    have ea : s.filter (· ∈ A) = A := by ext; simp [A]
    have er : s.filter (· ∈ r) = r := by ext; simp [r,active]
    rw [ea,er,sum_const,nsmul_eq_mul]
  have empty : r = ∅ := by
    by_contra hn
    obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hn
    have ⟨_,h0,h1⟩ := mem_filter.mp ha
    have ht' : r = {a} := eq_singleton_iff_unique_mem.mpr
      ⟨ha,fun x hh => card_le_one.mp hm x hh a ha⟩
    rw [ht',sum_singleton] at sumid
    rcases lt_or_ge A.card k with hh|hh
    · have hx : (A.card:ℝ)+1 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt hh)
      linarith only [sumid,h1,mul_le_mul_of_nonneg_right hx hl.le]
    have hx : (k:ℝ) ≤ A.card := Nat.cast_le.mpr hh
    linarith only [sumid,h0,mul_le_mul_of_nonneg_right hx hl.le]
  rw [empty,sum_empty,add_zero] at sumid
  refine ⟨A,filter_subset .., Nat.cast_injective (mul_right_cancel₀ hl.ne' sumid.symm), ?_⟩
  intro i hi
  simpa only [empty,notMem_empty,ite_false,add_zero] using eq i hi

theorem round (hs : ∀ x y, q x y = q y x) (hd : ∀ x, q x x = 0)
    (hq : ∀ x y, 0 ≤ q x y) (hl : 0 < L)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ L) (ht : ∑ i ∈ s, w i = (k:ℝ)*L) :
    ∃ A ⊆ s, A.card = k ∧
      L^2 * (∑ a ∈ A, ∑ b ∈ A.erase a, q a b) ≤ bill s q w w := by
  obtain ⟨v,hv,he,hb,hm⟩ := reduce hs hd hq hw
  obtain ⟨A,hA,hk,hf⟩ := integral hl hv (he.trans ht) hm
  have ei : s.filter (· ∈ A) = A := by
    ext i
    simp only [mem_filter, and_iff_right_of_imp (fun h => hA h)]
  have rate_eq (i) : rate s q v i = L * ∑ j ∈ A, q i j := by
    unfold rate
    calc
      _ = ∑ j ∈ s, if j ∈ A then L * q i j else 0 := by
        refine sum_congr rfl fun j hj => ?_
        simp only [hf j hj,ite_mul,zero_mul]
      _ = _ := by rw [←sum_filter,ei,←mul_sum]
  refine ⟨A,hA,hk,le_trans (le_of_eq ?_) hb⟩
  unfold bill
  symm
  calc
    _ = ∑ i ∈ s, if i ∈ A then L * (L * ∑ j ∈ A, q i j) else 0 := by
      refine sum_congr rfl fun i hi => ?_
      simp only [hf i hi,rate_eq,ite_mul,zero_mul]
    _ = _ := by
      rw [←sum_filter,ei,mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [←sum_erase_add _ _ hi,hd,add_zero,sq,mul_assoc]

end
end Swap
end ThreeWindows

#print axioms ThreeWindows.Swap.reduce
#print axioms ThreeWindows.Swap.integral
#print axioms ThreeWindows.Swap.round
