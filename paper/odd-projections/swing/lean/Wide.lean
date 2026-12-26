import FirstTurn
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1200000

namespace FourStack
variable (S : Four)


def width (i : ℕ) (θ : ℝ) := U S i θ - L S i θ

theorem width_nn (i : ℕ) (θ : ℝ) : 0 ≤ width S i θ :=
  sub_nonneg.mpr (bounds S _ _ _ (upper S i θ)).1

theorem antipodes (i : ℕ) (θ : ℝ) :
    R S i θ + R S i (θ+Real.pi) =
      (width S i θ + width S (i+1) θ)/(S.h (i+1)-S.h i) := by
  rw [Ropp]
  change (U S i θ-L S (i+1) θ)/_ + _ = _
  unfold width
  rw [←add_div]
  ring

theorem adjacent (hn : ¬wins S) :
    (∀ θ, R S 0 θ = R S 1 θ ∧ R S 2 θ < R S 1 θ) ∨
    (∀ θ, R S 1 θ = R S 2 θ ∧ R S 0 θ < R S 1 θ) := by
  rcases four_layer_circle_obstruction S.P S.hp S.h S.inc hn with a|b|c
  · exact Or.inl fun θ => ⟨(a θ).1,(a θ).2.trans_eq (a θ).1⟩
  · exact (hn (pivot S (fun θ => ⟨(b θ).2,(b θ).2.trans_eq (b θ).1⟩))).elim
  · exact .inr c

theorem ratios (hn : ¬wins S) :
    let a := S.h 1-S.h 0
    let b := S.h 2-S.h 1
    let c := S.h 3-S.h 2
    (∀ θ, 0 < width S 1 θ ∧ (b-a)*width S 1 θ = a*width S 2 θ ∧
      width S 2 θ/c < width S 1 θ/a) ∨
    (∀ θ, 0 < width S 2 θ ∧ (b-c)*width S 2 θ = c*width S 1 θ ∧
      width S 1 θ/a < width S 2 θ/c) := by
  have ha : 0 < S.h 1-S.h 0 := sub_pos.mpr (S.inc 0 (by decide))
  have hb : 0 < S.h 2-S.h 1 := sub_pos.mpr (S.inc 1 (by decide))
  have hc : 0 < S.h 3-S.h 2 := sub_pos.mpr (S.inc 2 (by decide))
  have e0 (θ) : R S 0 θ + R S 0 (θ+Real.pi) = width S 1 θ / (S.h 1-S.h 0) := by
    rw [antipodes, show width S 0 θ = 0 from sub_eq_zero.mpr
      ((ends S θ).1.trans (ends S θ).2.1.symm),zero_add]
  have e2 (θ) : R S 2 θ + R S 2 (θ+Real.pi) = width S 2 θ / (S.h 3-S.h 2) := by
    rw [antipodes, show width S (2+1) θ = 0 from sub_eq_zero.mpr
      ((ends S θ).2.2.1.trans (ends S θ).2.2.2.symm),add_zero]
  rcases adjacent S hn with h|h
  · left
    intro θ
    have e := congrArg₂ (· + ·) (h θ).1 (h (θ+Real.pi)).1
    have i := add_lt_add (h θ).2 (h (θ+Real.pi)).2
    rw [←e,e0,e2] at i
    rw [e0,antipodes] at e
    have u := (div_eq_div_iff ha.ne' hb.ne').mp e
    exact ⟨by simpa using (lt_div_iff₀ ha).mp ((div_nonneg (width_nn S 2 θ) hc.le).trans_lt i),
      by linarith only [u],i⟩
  · right
    intro θ
    have e := congrArg₂ (· + ·) (h θ).1 (h (θ+Real.pi)).1
    have i := add_lt_add (h θ).2 (h (θ+Real.pi)).2
    rw [e,e0,e2] at i
    rw [e2,antipodes] at e
    have u := (div_eq_div_iff hb.ne' hc.ne').mp e
    exact ⟨by simpa using (lt_div_iff₀ hc).mp ((div_nonneg (width_nn S 1 θ) ha.le).trans_lt i),
      by linarith only [u],i⟩

theorem midway (hn : ¬wins S) :
    min (S.h 1-S.h 0) (S.h 3-S.h 2) ≤ S.h 2-S.h 1 ∧
    S.h 2-S.h 1 < (S.h 1-S.h 0)+(S.h 3-S.h 2) := by
  have ha : 0 < S.h 1-S.h 0 := sub_pos.mpr (S.inc 0 (by decide))
  have hc : 0 < S.h 3-S.h 2 := sub_pos.mpr (S.inc 2 (by decide))
  rcases ratios S hn with h|h
  · obtain ⟨p,e,i⟩ := h 0
    have hi := (div_lt_div_iff₀ hc ha).mp i
    have ll := mul_nonneg ha.le (width_nn S 2 0)
    exact ⟨le_trans (min_le_left _ _) ((mul_le_mul_iff_left₀ p).mp (by linarith only [ll,e])),
      (mul_lt_mul_iff_left₀ p).mp (by linarith only [hi,e])⟩
  · obtain ⟨p,e,i⟩ := h 0
    have hi := (div_lt_div_iff₀ ha hc).mp i
    have ll := mul_nonneg hc.le (width_nn S 1 0)
    exact ⟨le_trans (min_le_right _ _) ((mul_le_mul_iff_left₀ p).mp (by linarith only [ll,e])),
      (mul_lt_mul_iff_left₀ p).mp (by linarith only [hi,e])⟩

theorem wide_middle (h : (S.h 1-S.h 0)+(S.h 3-S.h 2) ≤ S.h 2-S.h 1) : wins S := by
  by_contra hn
  exact (midway S hn).2.not_ge h

#print axioms adjacent
#print axioms ratios
#print axioms wide_middle
end FourStack
end
end OddProjectionResearch
