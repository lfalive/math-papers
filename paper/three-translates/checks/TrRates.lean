import TrBound

namespace ThreeWindows
open Finset
noncomputable section

def Valid (N : ℕ) (B : Finset ℕ) (Y R : ℝ) (A : Finset ℕ) :=
  (∀ a ∈ A, 100*a ≤ N) ∧ 10*(N:ℝ) ≤ A.card*Y ∧
  (N:ℝ)*cost B A ≤ R*(A.card*Y)^2

def Check (p : ℕ) (b R : ℝ) : Prop :=
  ((p:ℝ)+1)*gain p (1/1000000000)*mainCap*b +
    ((p:ℝ)+1)*factor p*(2*globalCap*excess) +
    2*p*(100026/1000)*b^2 ≤ ((p:ℝ)+1)*factor p*R

theorem numerical :
    Check 73 (273357/100000) 10 ∧ Check 99 (3683002247/1000000000) (1349676/100000) := by
  norm_num [Check,gain,factor,mainCap,globalCap,excess]

variable {N : ℕ} {B : Finset ℕ} {Y : ℝ}

theorem Bounds.apply_check (h : Bounds N B Y) {p : ℕ} {b R : ℝ}
    (hm : (B.card:ℝ) ≤ b*Y) (hc : Check p b R) :
    ∃ A, A.card = width N ∧ Valid N B Y R A := by
  have hn := h.large
  have hy : 0 ≤ Y := by linarith only [h.size]
  have hC : 0 ≤ mainCap := by norm_num [mainCap]
  have hE : 0 ≤ globalCap := by norm_num [globalCap]
  obtain ⟨A,hA,hk,hcost⟩ := select_shifts (T := span N)
    h.support (by positivity : 0 ≤ globalCap*width N*Y/N)
      (by positivity : 0 ≤ mainCap*width N*Y/N) (fun x => (h.envelopes x).1) h.clipping p
  obtain ⟨hw,_,h₁,h₂,_⟩ := sizes hn
  refine ⟨A,hk,?_,?_,?_⟩
  · intro a ha
    have ha' := mem_range.mp (hA ha)
    unfold width span at ha'
    omega
  · rw [hk]
    linarith only [hw,mul_le_mul_of_nonneg_left h.size (Nat.cast_nonneg (α := ℝ) (width N))]
  rw [hk]
  exact scaled_bound hC hy (by norm_num : (0:ℝ) ≤ 1/1000000000) h₁ h₂ hm hcost (by omega) hc

theorem mass_sufficient (h : Bounds N B Y)
    (hm : (B.card:ℝ) ≤ 273357/100000*Y) :
    ∃ A, A.card = width N ∧ Valid N B Y 10 A :=
  h.apply_check hm numerical.1

theorem uniform_price (h : Bounds N B Y)
    (hm : (B.card:ℝ) ≤ 3683002247/1000000000*Y) :
    ∃ A, A.card = width N ∧ Valid N B Y (1349676/100000) A :=
  h.apply_check hm numerical.2

end
end ThreeWindows

#print axioms ThreeWindows.numerical
#print axioms ThreeWindows.Bounds.apply_check
#print axioms ThreeWindows.mass_sufficient
#print axioms ThreeWindows.uniform_price
