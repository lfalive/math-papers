import Interp389
import Drawing389

/-! A lower bound on the mean gain obtained from each live vertex. -/
open Finset SimpleGraph
namespace WoW389.Lottery
noncomputable section
variable {T : Type} {B : Pool T}
variable {d t : ℕ} {j : T → ℕ}

theorem low_mean (h : ∀ i ∈ B.s, j i ≤ 1)
    (hm : B.av (fun i => (j i:ℝ)) = prob t) (ht : t ≤ P) :
    (line d t:ℝ) = P * B.av (fun i => (benefit d (j i):ℝ)) := by
  have he : B.av (fun i => (benefit d (j i):ℝ)) =
      B.av (fun i => (first d:ℝ)*(j i:ℝ)) := by
    apply B.eq
    intro i hi
    rcases (show j i = 0 ∨ j i = 1 by have := h i hi; omega) with hz|hz <;>
      simp [benefit,hz]
  rw [he,B.scale,hm,line,min_eq_right ht,Nat.sub_eq_zero_of_le ht,zero_mul,add_zero,
    Nat.cast_mul,prob]
  have := Ppos
  field_simp

theorem high_mean (hd : 3 ≤ d ∧ d ≤ 17) (h : ∀ i ∈ B.s, 1 ≤ j i ∧ j i ≤ 2)
    (hm : B.av (fun i => (j i:ℝ)) = prob t) (ht : P ≤ t) :
    (line d t:ℝ) = P * B.av (fun i => (benefit d (j i):ℝ)) := by
  have he : B.av (fun i => (benefit d (j i):ℝ)) =
      B.av (fun i => (first d:ℝ) + ((second d-first d:ℕ):ℝ)*((j i:ℝ)-1)) := by
    apply B.eq
    intro i hi
    rcases (show j i = 1 ∨ j i = 2 by have := h i hi; omega) with hz|hz
    · simp [benefit,hz]
    · have le := (test_ok hd).1.2.2.2.2.1
      simp [benefit,hz,Nat.cast_sub le]
      ring
  rw [he,B.add,B.const,B.scale,B.sub,hm,B.const,line,min_eq_left ht,Nat.cast_add,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ht,prob]
  have := Ppos
  field_simp

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {F : Finset V} {D : T → Net V} {x : V}

theorem Mixture.mean_value (h : Mixture G F B D) (hx : live G F x) :
    (line (G.degree x) (target G F x):ℝ) =
      P * B.av (fun i => (benefit (G.degree x) (degree (D i) x):ℝ)) := by
  rcases le_total (target G F x) P with ht|ht
  · exact low_mean (fun i hi => h.low i hi _ hx ht) (h.mean_degree G hx) ht
  · exact high_mean hx.2
      (fun i hi => ⟨h.high i hi _ hx ht,(h.good i hi).1.2 x⟩) (h.mean_degree G hx) ht

theorem Mixture.mean_gain (h : Mixture G F B D) (ht : tight G F) (hx : live G F x) :
    tax (G.degree x) ≤ B.av (fun i => gain (G.degree x) (degree (D i) x)) +
      prob (fine (smallN G F x)) := by
  have h1 := Nat.cast_le (α := ℝ) |>.mpr (target_ok G ht hx).2
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,h.mean_value G hx] at h1
  have h2 : B.av (fun i => (benefit (G.degree x) (degree (D i) x):ℝ)) ≤
      B.av (fun i => (P:ℝ) * gain (G.degree x) (degree (D i) x)) :=
    B.le fun i hi => gain_floor hx.2 ((h.good i hi).1.2 x)
  rw [B.scale] at h2
  rw [← mul_add,mul_le_mul_iff_right₀ Ppos] at h1
  rw [tax,prob,div_le_iff₀ Ppos,add_mul,div_mul_cancel₀ _ Ppos.ne',mul_comm]
  exact h1.trans (add_le_add_left h2 _)

#print axioms Mixture.mean_gain
end
end WoW389.Lottery
