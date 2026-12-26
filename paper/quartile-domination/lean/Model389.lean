import Tight389
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Finset SimpleGraph
namespace WoW389
abbrev Tag := Fin 50
abbrev World (V : Type) := V → Tag
variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def avg (f : World V → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card (World V) : ℝ)
noncomputable def ind (p : Prop) [Decidable p] : ℝ := if p then 1 else 0
@[simp] theorem ind_true (p : Prop) [Decidable p] (hp : p) : ind p = 1 :=
  ite_eq_left hp
@[simp] theorem ind_false (p : Prop) [Decidable p] (hp : ¬p) : ind p = 0 :=
  ite_eq_right hp
theorem ind_nn (p : Prop) [Decidable p] : 0 ≤ ind p := by
  unfold ind; split <;> simp
theorem ind_mul (p q : Prop) [Decidable p] [Decidable q] :
    ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq,ind]
theorem ind_neg (p : Prop) [Decidable p] : ind (¬p) = 1 - ind p := by
  by_cases h : p <;> simp [ind,h]
theorem ind_le {p q : Prop} [Decidable p] [Decidable q] (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_true _ hp,ind_true _ (h hp)]
  · rw [ind_false _ hp]; exact ind_nn q

theorem worlds_pos : 0 < (Fintype.card (World V) : ℝ) := by
  have : 0 < Fintype.card (World V) := Fintype.card_pos
  exact_mod_cast this

theorem avg_const (c : ℝ) : avg (fun _ : World V => c) = c := by
  have h := worlds_pos (V := V)
  simp [avg]

theorem avg_mono {f g : World V → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (worlds_pos (V := V)).le

theorem avg_nonneg {f : World V → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f := by
  simpa only [avg_const] using avg_mono (f := fun _ => 0) h

theorem avg_add (f g : World V → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg,sum_add_distrib,add_div]

theorem avg_sub (f g : World V → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg,sum_sub_distrib,sub_div]

theorem avg_sum {ι : Type} (s : Finset ι) (f : ι → World V → ℝ) :
    avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg (f i) := by
  unfold avg
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

theorem assoc_avg {f g : World V → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (h1 : Monotone f) (h2 : Monotone g) :
    avg f * avg g ≤ avg (fun x => f x * g x) := by
  have s := fkg (μ := fun _ : World V => (1:ℝ)) (f := f) (g := g)
    (fun _ => by simp) hf hg h1 h2 (fun _ _ => le_rfl)
  simp only [one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one] at s
  have h := worlds_pos (V := V)
  unfold avg
  field_simp
  simpa [mul_comm] using s

def switchAt (u : V) : (World V × Tag) ≃ (World V × Tag) where
  toFun z := (Function.update z.1 u z.2,z.1 u)
  invFun z := (Function.update z.1 u z.2,z.1 u)
  left_inv z := by simp
  right_inv z := by simp

theorem avg_isolate (u : V) (f : World V → ℝ) (g : Tag → ℝ)
    (h : ∀ x c, f (Function.update x u c) = f x) :
    avg (fun x => g (x u) * f x) = ((∑ c, g c)/50) * avg f := by
  let F := fun z : World V × Tag => g (z.1 u)*f z.1
  have z := Equiv.sum_comp (switchAt u) F
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at z
  simp only [F,switchAt,Equiv.coe_fn_mk,Function.update_self,h,← sum_mul,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at z
  have hz := worlds_pos (V := V)
  unfold avg
  field_simp
  simp only [mul_assoc,← mul_sum] at z
  norm_num at z
  linarith

end WoW389
#print axioms WoW389.assoc_avg
#print axioms WoW389.avg_isolate
