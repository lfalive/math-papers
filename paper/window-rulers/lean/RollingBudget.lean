import ClusterBudget

open Finset
open scoped Classical
noncomputable section
namespace Rolling

open ClusterLabel
variable {S T J : Finset ℕ} {P : ℕ → Finset ℕ}
variable {V : ℕ → ℕ → Finset ℕ} {E : ℕ → ℕ → ℕ → ℕ} {r h M : ℕ}

/-- The cost at an ordered pair is paid by any common piece.
Different pieces may use different upper bounds. -/
def bill (P : ℕ → Finset ℕ) (V : ℕ → ℕ → Finset ℕ)
    (E : ℕ → ℕ → ℕ → ℕ) (M t i j : ℕ) :=
  if i ∈ P t then
    if j ∈ P t then (if j ∈ V t i then M else 0) + E t i j else 0
  else 0

lemma local_sum (hr : 0 < r) {t : ℕ} (hf : WindowPatches.forks (V t) (P t) ≤ r^3)
    (hp : penalty (E t) (P t) ≤ h^2) (M : ℕ) (T : Finset ℕ) :
    ∑ i ∈ T, ∑ j ∈ T, bill P V E M t i j ≤ (M*(2*r)+h)*(T ∩ P t).card := by
  let W := T ∩ P t
  have hsub : W ⊆ P t := inter_subset_right
  have hc : ∑ i ∈ T, ∑ j ∈ T, bill P V E M t i j =
      M * WindowPatches.total (V t) W + ∑ i ∈ W, ∑ j ∈ W, E t i j := by
    unfold WindowPatches.total
    rw [mul_sum, ← sum_add_distrib]
    conv => rhs; arg 1; change T ∩ P t
    rw [← filter_mem_eq_inter, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ P t
    · simp only [bill,hi,ite_true]
      rw [← sum_filter, filter_mem_eq_inter, sum_add_distrib, ← sum_filter,
        filter_mem_eq_inter, inter_comm _ (V t i), sum_const, smul_eq_mul,
        Nat.mul_comm _ M]
    · simp [bill,hi]
  rw [hc, add_mul, mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (WindowPatches.one_side hr hf hsub))
    (excess hp hsub)

/-- Sum local bills on an arbitrary induced set. Each vertex lies in at
most two pieces, including the initial and final blocks. -/
theorem merged (hr : 0 < r) (ht : T ⊆ S)
    (hd : ∀ i ∈ S, (J.filter fun t => i ∈ P t).card ≤ 2)
    (hf : ∀ t ∈ J, WindowPatches.forks (V t) (P t) ≤ r^3)
    (hp : ∀ t ∈ J, penalty (E t) (P t) ≤ h^2) (M : ℕ) :
    ∑ i ∈ T, ∑ j ∈ T, ∑ t ∈ J, bill P V E M t i j ≤
      2*(M*(2*r)+h)*T.card := by
  have cap : ∑ t ∈ J, (T ∩ P t).card ≤ 2*T.card := by
    simp_rw [← filter_mem_eq_inter, card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ _i ∈ T, 2 := by
        apply sum_le_sum
        intro i hi
        rw [← card_filter]
        exact hd i (ht hi)
      _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
  have hswap (i : ℕ) : ∑ j ∈ T, ∑ t ∈ J, bill P V E M t i j =
      ∑ t ∈ J, ∑ j ∈ T, bill P V E M t i j := sum_comm
  simp_rw [hswap]
  rw [sum_comm]
  apply (sum_le_sum fun t ht' => local_sum hr (hf t ht') (hp t ht') M T).trans
  rw [← mul_sum]
  exact (Nat.mul_le_mul_left _ cap).trans_eq (by ring)

/-- One choice on the whole finite family, allowing multiple distinct
restrictions from a single neighbour. -/
theorem simultaneous (hr : 0 < r)
    (hd : ∀ i ∈ S, (J.filter fun t => i ∈ P t).card ≤ 2)
    (hf : ∀ t ∈ J, WindowPatches.forks (V t) (P t) ≤ r^3)
    (hp : ∀ t ∈ J, penalty (E t) (P t) ≤ h^2)
    (A : ℕ → Finset ℤ) (ban : ℕ → ℕ → ℤ → Finset ℤ)
    (hs : ∀ i j x y, x ∈ ban i j y ↔ y ∈ ban j i x)
    (hc : ∀ i ∈ S, ∀ j ∈ S, ∀ y,
      (ban i j y).card ≤ ∑ t ∈ J, bill P V E M t i j)
    (ha : ∀ i ∈ S, 2*(M*(2*r)+h) < (A i).card) :
    ∃ f : ℕ → ℤ, Valid A ban S f := by
  apply extend A ban hs _ ha
  intro T ht hne
  have hsum := merged hr ht hd hf hp M
  have hmax : ∑ i ∈ T, ∑ j ∈ T, ∑ t ∈ J, bill P V E M t i j ≤
      ∑ _i ∈ T, 2*(M*(2*r)+h) := hsum.trans_eq (by rw [sum_const,smul_eq_mul,mul_comm])
  obtain ⟨i,hi,hl⟩ := exists_le_of_sum_le hne hmax
  exact ⟨i,hi,fun f => (sum_le_sum fun j hj => hc i (ht hi) j (ht hj) (f j)).trans hl⟩

end Rolling
