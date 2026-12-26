import Grid389

/-! Weighted product measures on finite ordered grids. -/
open Finset
namespace WoW389.Pri
noncomputable section

abbrev Draw (U : Type) (N : ℕ) := U → Fin N

structure Law (U : Type) (N : ℕ) where
  w : U → Fin N → ℝ
  nn : ∀ u i, 0 ≤ w u i
  total : ∀ u, ∑ i, w u i = 1

namespace Law
variable {U : Type} [Fintype U] [DecidableEq U] {N : ℕ} (L : Law U N)

def mass (x : Draw U N) : ℝ := ∏ u, L.w u (x u)
def av (f : Draw U N → ℝ) := ∑ x, L.mass x * f x

omit [DecidableEq U] in
theorem mass_nn (x : Draw U N) : 0 ≤ L.mass x :=
  prod_nonneg fun _ _ => L.nn _ _

theorem mass_total : ∑ x, L.mass x = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (κ := fun _ => Fin N) L.w]
  simp [L.total]

theorem av_const (c : ℝ) : L.av (fun _ => c) = c := by
  rw [av,← sum_mul,L.mass_total,one_mul]

theorem av_mono {f g : Draw U N → ℝ} (h : ∀ x, f x ≤ g x) : L.av f ≤ L.av g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (L.mass_nn x)

theorem av_nn {f : Draw U N → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ L.av f := by
  simpa only [av_const] using L.av_mono (f := fun _ => 0) h

theorem av_add (f g : Draw U N → ℝ) : L.av (fun x => f x + g x) = L.av f + L.av g := by
  simp only [av,mul_add,sum_add_distrib]

theorem av_sub (f g : Draw U N → ℝ) : L.av (fun x => f x - g x) = L.av f - L.av g := by
  simp only [av,mul_sub,sum_sub_distrib]

theorem av_sum {ι : Type} (s : Finset ι) (f : ι → Draw U N → ℝ) :
    L.av (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, L.av (f i) := by
  simp only [av,mul_sum]
  rw [sum_comm]

theorem av_mul (c : ℝ) (f : Draw U N → ℝ) : L.av (fun x => c * f x) = c * L.av f := by
  simp only [av,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem av_assoc {f g : Draw U N → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (h1 : Monotone f) (h2 : Monotone g) :
    L.av f * L.av g ≤ L.av (fun x => f x * g x) := by
  have hm : ∀ a b, L.mass a * L.mass b ≤ L.mass (a ⊓ b) * L.mass (a ⊔ b) := by
    intro a b
    apply le_of_eq
    simp only [mass,← prod_mul_distrib]
    refine prod_congr rfl ?_
    intro u _
    rcases le_total (a u) (b u) with h|h
    · simp [inf_eq_left.mpr h,sup_eq_right.mpr h]
    · simp [inf_eq_right.mpr h,sup_eq_left.mpr h,mul_comm]
  have h := fkg f g L.mass L.mass_nn hf hg h1 h2 hm
  rwa [mass_total,one_mul] at h

theorem assoc_many {ι : Type} (s : Finset ι) (p : ι → Draw U N → Prop)
    [∀ i, DecidablePred (p i)] (h : ∀ i ∈ s, Monotone (p i)) :
    ∏ i ∈ s, L.av (fun x => ind (p i x)) ≤ L.av (fun x => ind (∀ i ∈ s, p i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ind,av_const]
  | @insert a s ha ih =>
    have he : ∀ x, ind (∀ i ∈ insert a s, p i x) =
        ind (p a x) * ind (∀ i ∈ s, p i x) := by
      intro x
      simp only [forall_mem_insert, ind_mul]
    have hm : ∀ i ∈ s, Monotone (p i) := fun i hi => h i (mem_insert_of_mem hi)
    rw [prod_insert ha]
    simp_rw [he]
    refine (mul_le_mul_of_nonneg_left (ih hm) (L.av_nn fun _ => ind_nn _)).trans ?_
    apply L.av_assoc (fun _ => ind_nn _) (fun _ => ind_nn _)
    · exact fun _ _ hxy => ind_le (h a (mem_insert_self _ _) hxy)
    · exact fun _ _ hxy => ind_le (fun hx i hi => hm i hi hxy (hx i hi))

def switch (u : U) : (Draw U N × Fin N) ≃ (Draw U N × Fin N) where
  toFun z := (Function.update z.1 u z.2,z.1 u)
  invFun z := (Function.update z.1 u z.2,z.1 u)
  left_inv z := by simp
  right_inv z := by simp

theorem swap (u : U) (x : Draw U N) (c : Fin N) :
    L.mass (Function.update x u c) * L.w u (x u) = L.mass x * L.w u c := by
  unfold mass
  rw [← mul_prod_erase _ _ (mem_univ u),← mul_prod_erase univ (fun v => L.w v (x v)) (mem_univ u)]
  rw [Function.update_self,mul_right_comm,mul_comm (L.w u c),mul_right_comm]
  congr 2
  exact prod_congr rfl fun v hv => by rw [Function.update_of_ne (mem_erase.mp hv).1]

theorem condition (u : U) (f : Fin N → Draw U N → ℝ)
    (h : ∀ t x c, f t (Function.update x u c) = f t x) :
    L.av (fun x => f (x u) x) = ∑ t, L.w u t * L.av (f t) := by
  let F := fun z : Draw U N × Fin N => L.mass z.1 * L.w u z.2 * f (z.1 u) z.1
  have z := Equiv.sum_comp (switch u) F
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at z
  simp only [F,switch,Equiv.coe_fn_mk,Function.update_self,h,swap] at z
  rw [sum_comm] at z
  have h1 : ∀ x : Draw U N, ∑ t, L.mass x * L.w u t * f (x u) x = L.mass x * f (x u) x :=
    fun x => by rw [← sum_mul,← mul_sum,L.total,mul_one]
  simp_rw [h1] at z
  rw [av,← z]
  refine sum_congr rfl fun t _ => ?_
  rw [av,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem isolate (u : U) (f : Draw U N → ℝ) (g : Fin N → ℝ)
    (h : ∀ x c, f (Function.update x u c) = f x) :
    L.av (fun x => g (x u) * f x) = (∑ c, L.w u c * g c) * L.av f := by
  rw [condition L u (fun t x => g t * f x) (by intro t x c; rw [h]),sum_mul]
  exact sum_congr rfl fun _ _ => by rw [av_mul,mul_assoc]

#print axioms assoc_many
#print axioms condition
end Law
end
end WoW389.Pri
