import RoundRobin

/- A tail bound for functions of ten independent row samples. The input
   for each pair is just an upper bound on its own weighted mean. -/
noncomputable section

namespace PairTails.Match

open Finset

def lineup (a : Round) : Game × Bool ≃ Club :=
  Equiv.ofBijective (slot a) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun s t h ↦ disjoint a s t h, by decide⟩)

variable {X : Type*} [Fintype X]

def pairWeight (w : Club → X → ℝ) (H : Edge → X → X → ℝ) (e : Edge)
    (x : Bool → X) : ℝ :=
  w e.2 (x true) * w e.1 (x false) * H e (x false) (x true)

def score (H : Edge → X → X → ℝ) (x : Club → X) (e : Edge) : ℝ :=
  H e (x e.1) (x e.2)

def weight (w : Club → X → ℝ) (x : Club → X) : ℝ := ∏ i, w i (x i)

theorem tensor (a : Round) (w : Club → X → ℝ) (H : Edge → X → X → ℝ) :
    (∑ x : Club → X, weight w x * ∏ b : Game, score H x (edge (a,b))) =
      ∏ b : Game, ∑ y : Bool → X, pairWeight w H (edge (a,b)) y := by
  let e : (Club → X) ≃ (Game → Bool → X) :=
    ((lineup a).symm.arrowCongr (Equiv.refl X)).trans (Equiv.curry Game Bool X)
  rw [Fintype.prod_sum, ← Equiv.sum_comp e]
  refine sum_congr rfl fun x _ ↦ ?_
  unfold weight
  rw [← (lineup a).prod_comp (fun i ↦ w i (x i)), Fintype.prod_prod_type, ← prod_mul_distrib]
  exact prod_congr rfl fun b _ ↦ by rw [Fintype.prod_bool]; rfl

theorem round_bound (a : Round) (w : Club → X → ℝ) (H : Edge → X → X → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hH : ∀ e ∈ pairs, ∀ x y, 0 ≤ H e x y ∧ H e x y ≤ 1)
    {p : ℝ} (hp : ∀ e ∈ pairs, (∑ y : Bool → X, pairWeight w H e y) ≤ p) :
    (∑ x : Club → X, weight w x * ∏ b : Game, score H x (edge (a,b))) ≤ p^5 := by
  have he (b : Game) : edge (a,b) ∈ pairs := mem_filter.mpr ⟨mem_univ _,left_lt a b⟩
  rw [tensor]
  have hs : (∏ _ : Game, p) = p^5 := by simp [Game]
  rw [← hs]
  refine prod_le_prod₀ ?_ fun b _ ↦ hp _ (he b)
  exact fun b _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (hw _ _) (hw _ _))
    (hH _ (he b) _ _).1

/-- If 301 out of the 360 oriented cross-row differences are forbidden,
    at least 301/8 units of the 45 unordered pair scores are present. -/
theorem tail (bad : Finset (Club → X)) (w : Club → X → ℝ) (H : Edge → X → X → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hH : ∀ e ∈ pairs, ∀ x y, 0 ≤ H e x y ∧ H e x y ≤ 1)
    {p : ℝ} (hp : ∀ e ∈ pairs, (∑ y : Bool → X, pairWeight w H e y) ≤ p)
    (hB : ∀ x ∈ bad, 301/8 ≤ ∑ e ∈ pairs, score H x e) :
    13/72 * ∑ x ∈ bad, weight w x ≤ p^5 := by
  let hit := fun (x : Club → X) (a : Round) ↦ ∏ b : Game, score H x (edge (a,b))
  have wn (x : Club → X) : 0 ≤ weight w x := prod_nonneg (fun _ _ ↦ hw _ _)
  have hn (x : Club → X) (a : Round) : 0 ≤ hit x a := prod_nonneg (fun b _ ↦
    (hH _ (mem_filter.mpr ⟨mem_univ _,left_lt a b⟩) _ _).1)
  have h : 13/8 * ∑ x ∈ bad, weight w x ≤ 9 * p^5 := by
    calc
      _ ≤ ∑ x ∈ bad, ∑ a, weight w x * hit x a := by
        rw [mul_sum]
        refine sum_le_sum fun x hx ↦ ?_
        rw [← mul_sum,mul_comm]
        exact mul_le_mul_of_nonneg_left (cover (score H x)
          (fun e he ↦ hH e he _ _) (hB x hx)) (wn x)
      _ ≤ ∑ x, ∑ a, weight w x * hit x a := sum_le_sum_of_subset_of_nonneg
        (subset_univ _) (fun x _ _ ↦ sum_nonneg fun a _ ↦ mul_nonneg (wn x) (hn x a))
      _ = ∑ a, ∑ x, weight w x * hit x a := sum_comm
      _ ≤ ∑ _ : Round, p^5 := sum_le_sum fun a _ ↦ round_bound a w H hw hH hp
      _ = _ := by simp [Round]
  linarith only [h]

#print axioms tensor
#print axioms round_bound
#print axioms tail

end PairTails.Match
