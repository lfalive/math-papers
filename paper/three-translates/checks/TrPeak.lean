import TrLoss
import Mathlib.Data.Nat.ModEq

/-! A single residue class modulo t. A small loss forces a small total mass. -/
namespace ThreeWindows
open Finset
noncomputable section

def fiber (n t : ℕ) (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ x ∈ range n, if x%t = r%t then f x else 0

def leak (f : ℕ → ℝ) (t x : ℕ) := f x * (1 - f (x+t))

variable {n t : ℕ} {f : ℕ → ℝ}

theorem peak (ht : 0 < t) (stop : Stops n f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (r : ℕ) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ (∀ x, x%t = r%t → f x ≤ a) ∧
      a ≤ fiber n t f r ∧ a + (1-a)*(fiber n t f r-a) ≤ fiber n t (leak f t) r := by
  induction n generalizing f r with
  | zero =>
    refine ⟨0, le_rfl, zero_le_one, fun x _ => (stop x (Nat.zero_le _)).le, ?_⟩
    simp [fiber]
  | succ n ih =>
    let g := fun x => f (x+1)
    let s := r + (t-1)
    have hg : Stops n g := fun x hx => stop (x+1) (by omega)
    have he : s+1 = r+t := by unfold s; omega
    have iff' (x : ℕ) : (x+1)%t = r%t ↔ x%t = s%t := by
      rw [show r%t = (s+1)%t by rw [he,Nat.add_mod_right]]
      exact Nat.ModEq.add_iff_right (Nat.ModEq.refl 1)
    have rec' (v : ℕ → ℝ) :
        fiber (n+1) t v r =
        fiber n t (fun x => v (x+1)) s + (if 0%t = r%t then v 0 else 0) := by
      unfold fiber
      rw [sum_range_succ']
      simp only [iff']
    have el : (fun x => leak f t (x+1)) = leak g t := by
      funext x
      simp only [leak,g,Nat.add_right_comm x 1 t]
    obtain ⟨a,ha,hu,hg',hm,hk⟩ := ih hg (fun x => hb _) s
    have hf (x : ℕ) (hx : x%t = r%t) : x = 0 ∨ f x ≤ a := by
      cases x with
      | zero => exact Or.inl rfl
      | succ x => exact Or.inr (hg' x ((iff' x).mp hx))
    rw [rec',rec',el]
    change ∃ b : ℝ, _ ∧ _ ∧ _ ∧
      b ≤ fiber n t g s + _ ∧ b + (1-b)*(fiber n t g s + _ - b) ≤ _
    by_cases h : 0%t = r%t
    · simp only [ite_eq_left h, show leak f t 0 = f 0*(1-f t) by simp [leak]]
      have ht' := (hf t (by simpa only [Nat.mod_self,Nat.zero_mod] using h)).resolve_left ht.ne'
      rcases le_total (f 0) a with hw|hw
      · refine ⟨a,ha,hu,fun x hx => (hf x hx).elim (fun hz => hz.symm ▸ hw) id,by linarith only [hm,(hb 0).1],?_⟩
        linarith only [hk,mul_le_mul_of_nonneg_left ht' (hb 0).1]
      refine ⟨f 0,(hb _).1,(hb 0).2,?_,by linarith only [hm,ha],?_⟩
      · intro x hx
        exact (hf x hx).elim (fun hz => by rw [hz]) (fun h' => h'.trans hw)
      linarith only [hk,mul_le_mul_of_nonneg_left ht' (hb 0).1,
        mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hm)]
    simp only [ite_eq_right h,add_zero]
    refine ⟨a,ha,hu,?_,hm,hk⟩
    intro x hx
    exact (hf x hx).resolve_left (by intro eq; exact h (eq ▸ hx))

theorem sparse_row (ht : 0 < t) (stop : Stops n f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (r : ℕ) :
    1 ≤ fiber n t (leak f t) r ∨ fiber n t f r ≤ 2 * fiber n t (leak f t) r := by
  obtain ⟨a,ha,hu,_,hm,hk⟩ := peak ht stop hb r
  rcases le_total 1 (fiber n t f r-a) with h|h
  · left
    linarith only [hk,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu)]
  right
  rcases le_total (2*a) 1 with he|he
  · linarith only [hk,ha,mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hm)]
  linarith only [hk,hu,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr he)]

end
end ThreeWindows

#print axioms ThreeWindows.peak
#print axioms ThreeWindows.sparse_row
