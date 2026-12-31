import OpLoad

/-! A two-region lower bound which retains the integrality of the observed counts. -/
namespace OptimalShift
open Finset
noncomputable section

def reps (B S : Finset ℕ) (x : ℕ) :=
  ((B ×ˢ S).filter (fun p => p.1+p.2=x)).card

variable {m n : ℕ} {B S : Finset ℕ}

theorem indicator_sum (B S : Finset ℕ) (x : ℕ) :
    (reps B S x:ℝ) = ∑ a ∈ S, mark B a x := by
  unfold reps mark
  rw [←sum_boole,sum_product,sum_comm]

theorem first_moment (hs : S ⊆ range (n+1)) (h : ∀ b ∈ B, b+n ≤ m) :
    ∑ i ∈ range (m+1), (reps B S i:ℝ) = (S.card:ℝ)*B.card := by
  simp_rw [indicator_sum]
  rw [sum_comm]
  suffices ∀ a ∈ S, (∑ x ∈ range (m+1), mark B a x) = B.card by
    rw [sum_congr rfl this,sum_const,nsmul_eq_mul]
  intro a ha
  unfold mark
  rw [sum_comm]
  have he (u) (hu : u ∈ B) :
      ∑ x ∈ range (m+1), (if u+a=x then (1:ℝ) else 0) = 1 := by
    have hx := h _ hu
    have hy := mem_range.mp (hs ha)
    rw [sum_ite_eq,ite_eq_left (mem_range.mpr (by omega))]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one]

theorem second_moment (hs : S ⊆ range (n+1)) (h : ∀ b ∈ B, b+n ≤ m) :
    ∑ i ∈ range (m+1), (reps B S i:ℝ)^2 = price B S + (S.card:ℝ)*B.card := by
  have hm (a) (ha : a ∈ S) : ∑ b ∈ S, gram m (mark B) (mark B) a b =
      (∑ b ∈ S.erase a, common B a b) + B.card := by
    simp_rw [common_gram h (Nat.le_of_lt_succ (mem_range.mp (hs ha)))]
    rw [←common_self B a,sum_erase_add _ _ ha]
  have e := sum_congr (s₁ := S) rfl hm
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at e
  refine Eq.trans ?_ e
  simp only [indicator_sum,sq,sum_mul,mul_sum,gram,dot]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [mul_comm]

theorem chord (x j : ℕ) : (2*(j:ℝ)+1)*x - j*((j:ℝ)+1) ≤ (x:ℝ)^2 := by
  rcases le_or_gt x j with h|h
  · have hu : (x:ℝ) ≤ j := Nat.cast_le.mpr h
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ (j:ℝ)+1-x by linarith only [hu])]
  have hl : (j:ℝ)+1 ≤ x := by exact_mod_cast h
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ (x:ℝ)-j by linarith only [hl])]

theorem two_regions (hs : S ⊆ range (n+1)) (h : ∀ b ∈ B, b+n ≤ m)
    {E : Finset ℕ} (he : E ⊆ range (m+1)) (j k : ℕ) :
    (2*(j:ℝ))*((S.card:ℝ)*B.card) +
      2*((k:ℝ)-j)*(∑ i ∈ E, (reps B S i:ℝ)) -
      (((m:ℝ)+1)-E.card)*j*((j:ℝ)+1) - E.card*k*((k:ℝ)+1) ≤ price B S := by
  have pt (i : ℕ) (_ : i ∈ range (m+1)) :
      (2*(j:ℝ)+1)*reps B S i - j*((j:ℝ)+1) +
      (if i ∈ E then 2*((k:ℝ)-j)*reps B S i -
        (k*((k:ℝ)+1)-j*((j:ℝ)+1)) else 0) ≤ (reps B S i:ℝ)^2 := by
    split
    · linarith only [chord (reps B S i) k]
    rw [add_zero]
    exact chord _ _
  have hE : (range (m+1)).filter (· ∈ E) = E := by
    ext i;exact mem_filter.trans ⟨fun p => p.2,fun e => ⟨he e,e⟩⟩
  have hv := sum_le_sum pt
  rw [sum_add_distrib,←sum_filter,hE,sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,
    first_moment hs h,second_moment hs h,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    card_range,Nat.cast_succ,←mul_sum] at hv
  linarith only [hv]

end
end OptimalShift

#print axioms OptimalShift.indicator_sum
#print axioms OptimalShift.first_moment
#print axioms OptimalShift.second_moment
#print axioms OptimalShift.chord
#print axioms OptimalShift.two_regions
