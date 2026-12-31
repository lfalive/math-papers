import OpCompare

/-! Off-diagonal prices from finite translate tables and prescribed cardinality. -/
namespace OptimalShift
open Finset
noncomputable section

def mark (B : Finset ℕ) (a x : ℕ) := ∑ u ∈ B, if u+a=x then (1:ℝ) else 0
def common (B : Finset ℕ) (a b : ℕ) :=
  (((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + b)).card : ℝ)
def price (B S : Finset ℕ) := ∑ a ∈ S, ∑ b ∈ S.erase a, common B a b
def law (S : Finset ℕ) (a : ℕ) : ℝ := if a ∈ S then 1/(S.card:ℝ) else 0

variable {m n : ℕ} {B S : Finset ℕ} {X : ℕ → ℕ → ℝ}

theorem law_sum (hs : S ⊆ range (n+1)) (g : ℕ → ℝ) :
    (∑ a ∈ range (n+1), law S a * g a) = 1/(S.card:ℝ) * ∑ a ∈ S, g a := by
  have he : (range (n+1)).filter (· ∈ S) = S := by
    ext i; exact mem_filter.trans ⟨fun p => p.2,fun h => ⟨hs h,h⟩⟩
  simp only [law,ite_mul,zero_mul,←sum_filter,he,←mul_sum]

theorem law_prob (hs : S ⊆ range (n+1)) (h : S.Nonempty) : Prob n (law S) := by
  have hp : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr h)
  constructor
  · intro i _
    unfold law
    split <;> positivity
  have he := law_sum hs (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at he
  rw [cdf,he]
  field_simp

theorem common_gram (h : ∀ b ∈ B, b+n ≤ m) {a : ℕ} (ha : a ≤ n) (c : ℕ) :
    gram m (mark B) (mark B) a c = common B a c := by
  unfold gram dot mark common
  rw [←sum_boole,sum_product]
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  have e : u+a < m+1 := by have := h u hu;omega
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,mem_range,ite_eq_left e]
  simp only [eq_comm]

theorem common_self (B : Finset ℕ) (a : ℕ) : common B a a = B.card := by
  unfold common
  rw [←sum_boole,sum_product]
  simp

theorem value_law (hs : S ⊆ range (n+1)) (X : ℕ → ℕ → ℝ) (m : ℕ) :
    value n m (law S) X =
      (1/(S.card:ℝ))^2 * ∑ a ∈ S, ∑ b ∈ S, gram m X X a b := by
  unfold value
  rw [dot_mix,quad,law_sum hs]
  simp_rw [law_sum hs]
  rw [←mul_sum]
  ring

theorem price_eq (hs : S ⊆ range (n+1)) (h : ∀ b ∈ B, b+n ≤ m) :
    value n m (law S) (mark B) =
      (1/(S.card:ℝ))^2 * (price B S + (S.card:ℝ)*B.card) := by
  rw [value_law hs]
  congr 1
  have he : (S.card:ℝ)*B.card = ∑ _ ∈ S, (B.card:ℝ) := by
    rw [sum_const,nsmul_eq_mul]
  rw [he,price,←sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  have hi := Nat.le_of_lt_succ (mem_range.mp (hs ha))
  simp_rw [common_gram h hi]
  rw [← common_self B a,sum_erase_add _ _ ha]

theorem finite_comparison (hs : S ⊆ range (n+1)) (hne : S.Nonempty)
    (h : ∀ b ∈ B, b+n ≤ m) {D V : ℝ}
    (hd : ∀ a ≤ n, ∀ i ≤ m, |cdf (fun j => mark B a j - X a j) i| ≤ D)
    (hv : ∀ a ≤ n, var m (X a) ≤ V) :
    |(1/(S.card:ℝ))^2 * (price B S + (S.card:ℝ)*B.card) -
      quad n (law S) (gram m X X) -
      value n m (law S) (fun a i => mark B a i - X a i)| ≤ 2*D*V := by
  have hh := compare (law_prob hs hne) hd hv
  rw [price_eq hs h] at hh
  unfold value at hh
  rw [dot_mix] at hh
  exact hh

end
end OptimalShift

#print axioms OptimalShift.law_sum
#print axioms OptimalShift.law_prob
#print axioms OptimalShift.common_gram
#print axioms OptimalShift.common_self
#print axioms OptimalShift.value_law
#print axioms OptimalShift.price_eq
#print axioms OptimalShift.finite_comparison
