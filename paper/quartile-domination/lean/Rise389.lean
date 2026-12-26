import Grid389

/-! Slices with a fixed number of labels above a threshold.
Raising one label at a time compares their unnormalised averages. -/
open Finset
namespace WoW389.Grid
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def layer (t : ℕ) (A : Finset V) (f : World V → ℝ) (k : ℕ) :=
  avg fun x => ind (hits t A x = k) * f x

def mass (t : ℕ) (A : Finset V) (k : ℕ) :=
  layer t A (fun _ => 1) k

theorem layer_nn (t : ℕ) (A : Finset V) {f : World V → ℝ} (hf : ∀ x, 0 ≤ f x) (k : ℕ) :
    0 ≤ layer t A f k := avg_nonneg fun x => mul_nonneg (ind_nn _) (hf x)

theorem mass_nn (t : ℕ) (A : Finset V) (k : ℕ) : 0 ≤ mass t A k :=
  layer_nn t A (fun _ => zero_le_one) k

theorem rise_one (t : ℕ) (ht : t ≤ 700) (A : Finset V) {u : V} (hu : u ∈ A)
    {f : World V → ℝ} (hm : Monotone f) (k : ℕ) :
    (700-(t:ℝ)) * avg (fun x =>
      ind ((x u).val < t) * (ind (hits t A x = k) * f x)) ≤
    (t:ℝ) * avg (fun x =>
      ind (t ≤ (x u).val) * (ind (hits t A x = k+1) * f x)) := by
  let low : World V × Tag → ℝ := fun z =>
    ind (t ≤ z.2.val) * (ind ((z.1 u).val < t) * (ind (hits t A z.1 = k) * f z.1))
  let high : World V × Tag → ℝ := fun z =>
    ind (z.2.val < t) * (ind (t ≤ (z.1 u).val) * (ind (hits t A z.1 = k+1) * f z.1))
  have hh : ∑ z, low z ≤ ∑ z, high z := by
    rw [← Equiv.sum_comp (switchAt u) high]
    refine sum_le_sum fun ⟨x,c⟩ _ => ?_
    simp only [low,high,switchAt,Equiv.coe_fn_mk,Function.update_self]
    by_cases hc : t ≤ c.val
    · by_cases hx : (x u).val < t
      · have he : hits t A (Function.update x u c) = hits t A x + 1 := by
          rw [← insert_erase hu,hits_ins (notMem_erase _ _),hits_ins (notMem_erase _ _),
            Function.update_self,hits_skip (notMem_erase _ _),ite_eq_right (not_lt.mpr hc),
            ite_eq_left hx]
        have hxy : x ≤ Function.update x u c := by
          intro v
          by_cases h : v = u
          · subst v
            rw [Function.update_self]
            exact (lt_of_lt_of_le hx hc).le
          · rw [Function.update_of_ne h]
        simp only [hc,hx,ind_true,one_mul,he,Nat.add_right_cancel_iff]
        exact mul_le_mul_of_nonneg_left (hm hxy) (ind_nn _)
      · simp [ind,hx]
    · simp [ind,hc]
  have h₀ : ∑ c : Tag, ind (c.val < t) = (t:ℝ) := by
    have h := below t ht
    rw [rate] at h
    linarith
  have h₁ : ∑ c : Tag, ind (t ≤ c.val) = 700-(t:ℝ) := by
    have h := above t ht
    rw [rate] at h
    linarith
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  simp only [low,high] at hh
  conv_lhs at hh =>
    arg 2; ext x
    change ∑ c : Tag, ind (t ≤ c.val)*(ind ((x u).val < t)*(ind (hits t A x = k)*f x))
    rw [← sum_mul,h₁]
  conv_rhs at hh =>
    arg 2; ext x
    change ∑ c : Tag, ind (c.val < t)*(ind (t ≤ (x u).val)*(ind (hits t A x = k+1)*f x))
    rw [← sum_mul,h₀]
  rw [← mul_sum,← mul_sum] at hh
  rw [avg,avg,← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hh worlds_pos.le

omit [Fintype V] [DecidableEq V] in
theorem pop (A : Finset V) (t : ℕ) (x : World V) :
    ∑ u ∈ A, ind (t ≤ (x u).val) = (hits t A x:ℝ) := ind_sum _ _

omit [Fintype V] [DecidableEq V] in
theorem vacant (A : Finset V) (t : ℕ) (x : World V) :
    ∑ u ∈ A, ind ((x u).val < t) = (A.card:ℝ) - hits t A x := by
  have hl : ∀ u, ind ((x u).val < t) = 1-ind (t ≤ (x u).val) := by
    intro u
    rw [← ind_neg]
    exact ind_congr not_le.symm
  simp_rw [hl]
  rw [sum_sub_distrib,pop]
  simp

theorem rise (t : ℕ) (ht : t ≤ 700) (A : Finset V)
    {f : World V → ℝ} (hm : Monotone f) (k : ℕ) :
    (700-(t:ℝ)) * ((A.card:ℝ)-k) * layer t A f k ≤
    (t:ℝ) * ((k:ℝ)+1) * layer t A f (k+1) := by
  have hh := sum_le_sum (s := A) fun _ hu => rise_one t ht A hu hm k
  have h₀ : ∀ x, ∑ u ∈ A, ind ((x u).val < t) * (ind (hits t A x = k) * f x) =
      ((A.card:ℝ)-k) * (ind (hits t A x = k) * f x) := by
    intro x
    rw [← sum_mul,vacant]
    by_cases h : hits t A x = k <;> simp [h]
  have h₁ : ∀ x, ∑ u ∈ A, ind (t ≤ (x u).val) * (ind (hits t A x = k+1) * f x) =
      ((k:ℝ)+1) * (ind (hits t A x = k+1) * f x) := by
    intro x
    rw [← sum_mul,pop]
    by_cases h : hits t A x = k+1 <;> simp [h]
  rw [← mul_sum,← mul_sum,← avg_sum A (fun u x =>
      ind ((x u).val < t) * (ind (hits t A x = k) * f x)),
      ← avg_sum A (fun u x => ind (t ≤ (x u).val) * (ind (hits t A x = k+1) * f x))] at hh
  simp_rw [h₀,h₁] at hh
  rw [avg_scale,avg_scale,← mul_assoc,← mul_assoc] at hh
  exact hh

theorem step_mass (t : ℕ) (ht : t ≤ 700) (A : Finset V) (k : ℕ) :
    (700-(t:ℝ)) * ((A.card:ℝ)-k) * mass t A k =
    (t:ℝ) * ((k:ℝ)+1) * mass t A (k+1) := by
  refine le_antisymm (rise t ht A (f := fun _ => (1:ℝ)) monotone_const k) ?_
  have hn : ∀ j, layer t A (fun _ => -1) j = -mass t A j := by
    intro j
    simp [mass,layer,avg,neg_div]
  have h := rise t ht A (f := fun _ => (-1:ℝ)) monotone_const k
  rw [hn,hn] at h
  linarith

theorem rising (t : ℕ) (hp : 0 < t) (ht : t ≤ 700) (A : Finset V) {f : World V → ℝ}
    (hm : Monotone f) {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ A.card) :
    layer t A f k * mass t A l ≤ layer t A f l * mass t A k := by
  induction l,hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih =>
    have h1 : (0:ℝ) ≤ 700-t := sub_nonneg.mpr (by exact_mod_cast ht)
    have h2 : (0:ℝ) ≤ (A.card:ℝ)-l := sub_nonneg.mpr (by exact_mod_cast (show l ≤ A.card by omega))
    apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ)*(l+1:ℝ) by positivity)
    calc
      _ = layer t A f k * ((t:ℝ)*(l+1:ℝ) * mass t A (l+1)) := by ring
      _ = ((700-(t:ℝ)) * ((A.card:ℝ)-l)) * (layer t A f k * mass t A l) := by
        rw [← step_mass t ht A]; ring
      _ ≤ ((700-(t:ℝ)) * ((A.card:ℝ)-l)) * (layer t A f l * mass t A k) :=
        mul_le_mul_of_nonneg_left (ih (by omega)) (mul_nonneg h1 h2)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (rise t ht A hm l) (mass_nn t A k)
        linarith only [h]

#print axioms rising
end
end WoW389.Grid
