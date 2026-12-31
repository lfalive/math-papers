import TailJoint

/- Application of the histogram inequalities to the shifted conditional
   moments. All input laws here are the unscaled probability laws. -/
noncomputable section

namespace PairTails.Row

open Finset Real

/-- The rows include both endpoints of each representation. -/
structure Mirror (A : Row) (a : ℤ) : Prop where
  closed : ∀ x ∈ A.points, a-x ∈ A.points
  equal : ∀ x ∈ A.points, A.atom (a-x) = A.atom x

lemma mirror (A I : Row) {a : ℤ} (h : Mirror A a) (t : ℤ) :
    conv A I (-2) t = conv A I 2 (t+2*a) := by
  apply sum_bij (fun x _ ↦ a-x) h.closed
  · exact fun _ _ _ _ hh ↦ sub_right_injective hh
  · intro x hx
    exact ⟨a-x,h.closed x hx,by ring⟩
  · intro x hx
    rw [h.equal x hx,show t + 2*a - 2*(a-x) = t - -2*x by ring]

/-- Bound the total mass of the two-copy expression, which has
    a repeated row. The only distinct-row input is for coefficient 2. -/
theorem total (A I : Row) {a : ℤ} (ha : Mirror A a) (S U : Finset ℤ)
    (u w : ℤ) (hU : ∀ x ∉ U, conv A I 2 x = 0)
    {b P L : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ P) (hP : ∀ z, I.atom z ≤ P)
    (hL : (∑ x ∈ U, leak b (conv A I 2 x)) ≤ L) :
    (∑ t ∈ S, joint A I u w t) ≤ b + P*L := by
  refine le_trans (erase A I S u w) ?_
  refine le_trans ?_ (average I U (conv A I 2) hU hb hp hP hL (u-w+2*a))
  exact le_of_eq (sum_congr rfl fun z _ ↦ by
    rw [mirror A I ha,show z+u-w+2*a = z+(u-w+2*a) by ring])

/-- Weighted product of the two conditional probabilities for
    four-row equations differing in one sign. B is the common law. -/
theorem changed (A I : Row) {a : ℤ} (ha : Mirror A a)
    (S T U : Finset ℤ) (u w : ℤ)
    (B : ℤ → ℝ) {c b V L K P D : ℝ}
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hv : 0 ≤ V)
    (hT : ∀ x ∉ T, conv I I 1 x = 0)
    (hU : ∀ x ∉ U, conv A I 2 x = 0)
    (hk : 0 ≤ K) (hK : ∀ x, A.atom x ≤ K)
    (hp : 0 ≤ P) (hP : ∀ z, I.atom z ≤ P)
    (hV : (∑ t ∈ S, leak c (B t)^2) ≤ V)
    (hL : (∑ x ∈ U, leak b (conv A I 2 x)) ≤ L)
    (hD : (∑ t ∈ T, conv I I 1 t ^ 3) ≤ D) :
    (∑ t ∈ S, joint A I u w t * B t) ≤
      c*(b+P*L) + √(V * √((b+P*L)*(K^3 * D))) := by
  let C := fun t ↦ if t ∈ S then B t else 0
  have hl : (∑ t ∈ S, leak c (C t)^2) ≤ V :=
    le_trans (le_of_eq (sum_congr rfl (fun t ht ↦ by simp [C,ht]))) hV
  have h := cubic S S (y := id) (Set.injOn_id _) C
    (fun x hx ↦ by simp [C,hx]) hc hv hl (joint A I u w) (fun t _ ↦ positive A I u w t)
    (total A I ha S U u w hU hb hp hP hL) (cube A I S T u w hk hK hT hD)
  exact le_trans (le_of_eq (sum_congr rfl (fun t ht ↦ by simp [C,ht]))) h

/-- Two different shifts. Here y(t) is the argument of the two-row
    convolution after the third endpoint is set to t. -/
theorem nonzero (I : Row) (δ : ℤ) (T : Finset ℤ)
    {y : ℤ → ℤ} (hy : Function.Injective y)
    (B : ℤ → ℝ) (hT : ∀ x ∉ T, B x = 0)
    {b K G V : ℝ} (hb : 0 ≤ b) (hv : 0 ≤ V) (hK : ∀ z, I.atom z ≤ K)
    (hV : (∑ t ∈ T, leak b (B t)^2) ≤ V)
    (hG : (∑ t ∈ I.points, I.atom t * I.atom (t+δ)) ≤ G) :
    (∑ t ∈ I.points, I.atom t * I.atom (t+δ) * B (y t)) ≤
      b*G + √(V*(K^2*G)) := by
  apply peak I.points T hy.injOn B hT hb hv hV (fun t ↦ I.atom t * I.atom (t+δ))
    (fun _ _ ↦ mul_nonneg (I.nonneg _) (I.nonneg _)) hG (sq_nonneg K)
  exact fun t _ ↦ (mul_le_mul (hK _) (hK _) (I.nonneg _) ((I.nonneg t).trans (hK t))).trans_eq
    (sq K).symm

#print axioms mirror
#print axioms total
#print axioms changed
#print axioms nonzero

end PairTails.Row
