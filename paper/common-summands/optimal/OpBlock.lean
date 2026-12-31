import OpBridge

/-! Averaging the candidate translation law over blocks. A block discrepancy
controls the load even if the individual observations oscillate. -/
namespace OptimalShift
open Finset
noncomputable section

variable {n m : ℕ} {X A : ℕ → ℕ → ℝ} {w : ℕ → ℝ} {D V : ℝ}

def lawMix (P : Finset (Finset ℕ)) (p : Finset ℕ → ℝ) (i : ℕ) :=
  ∑ S ∈ P, p S * law S i

variable {P : Finset (Finset ℕ)} {p : Finset ℕ → ℝ}

theorem block_sum (hs : ∀ S ∈ P, S ⊆ range (n+1)) (p : Finset ℕ → ℝ) (g : ℕ → ℝ) :
    (∑ i ∈ range (n+1), lawMix P p i * g i) =
    ∑ S ∈ P, p S * (1/(S.card:ℝ) * ∑ i ∈ S, g i) := by
  simp only [lawMix,sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun S hS => ?_
  rw [←mul_sum,law_sum (hs S hS)]

theorem block_prob (hs : ∀ S ∈ P, S ⊆ range (n+1)) (hne : ∀ S ∈ P, S.Nonempty)
    (hp : ∀ S ∈ P, 0 ≤ p S) (ht : ∑ S ∈ P, p S = 1) : Prob n (lawMix P p) := by
  constructor
  · intro i hi
    exact sum_nonneg fun S hS =>
      mul_nonneg (hp S hS) ((law_prob (hs S hS) (hne S hS)).1 i hi)
  have hh := block_sum hs p (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at hh
  rw [cdf,hh]
  refine Eq.trans ?_ ht
  refine sum_congr rfl fun S hS => ?_
  have hn : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr (hne S hS))
  field_simp

theorem block_cap (k : ℝ) (hd : ∀ S ∈ P, ∀ T ∈ P, ∀ i ∈ S, i ∈ T → S=T)
    (hc : ∀ S ∈ P, k*p S ≤ S.card) (i : ℕ) : k * lawMix P p i ≤ 1 := by
  by_cases hh : ∃ S ∈ P, i ∈ S
  · obtain ⟨S,hS,hi⟩ := hh
    unfold lawMix
    rw [sum_eq_single_of_mem S hS,law,ite_eq_left hi]
    · have hn : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩)
      rw [←mul_assoc,←mul_div_assoc,mul_one,div_le_one hn]
      exact hc S hS
    intro T hT he
    rw [law,ite_eq_right (fun h => he (hd T hT S hS i h hi)),mul_zero]
  have hz : lawMix P p i = 0 := by
    refine sum_eq_zero fun S hS => ?_
    rw [law,ite_eq_right (fun hi => hh ⟨S,hS,hi⟩),mul_zero]
  rw [hz,mul_zero]
  exact zero_le_one

theorem block_load (hs : ∀ S ∈ P, S ⊆ range (n+1)) (hne : ∀ S ∈ P, S.Nonempty)
    (hp : ∀ S ∈ P, 0 ≤ p S) (ht : ∑ S ∈ P, p S = 1)
    (hd : ∀ S ∈ P, ∀ x ≤ m, |∑ i ∈ S, A i x| ≤ S.card*D) (x : ℕ) (hx : x ≤ m) :
    |mix n (lawMix P p) A x| ≤ D := by
  rw [mix,block_sum hs]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have e : D = ∑ S ∈ P, p S * D := by rw [←sum_mul,ht,one_mul]
  conv_rhs => rw [e]
  refine sum_le_sum fun S hS => ?_
  have hn : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr (hne S hS))
  rw [abs_mul,abs_of_nonneg (hp S hS),abs_mul,abs_of_pos (one_div_pos.mpr hn)]
  apply mul_le_mul_of_nonneg_left _ (hp S hS)
  rw [one_div,inv_mul_le_iff₀ hn]
  exact hd S hS x hx

theorem block_value (hs : ∀ S ∈ P, S ⊆ range (n+1)) (hne : ∀ S ∈ P, S.Nonempty)
    (hp : ∀ S ∈ P, 0 ≤ p S) (ht : ∑ S ∈ P, p S = 1)
    (hd : ∀ S ∈ P, ∀ x ≤ m, |∑ i ∈ S, (A i x - X i x)| ≤ S.card*D)
    (hv : ∀ x ≤ m, |mix n (lawMix P p) X x| ≤ V) :
    |value n m (lawMix P p) A - value n m (lawMix P p) X| ≤
      ((m:ℝ)+1)*D*(2*V+D) := by
  let q := lawMix P p
  have err (x : ℕ) (hx : x ≤ m) : |mix n q A x - mix n q X x| ≤ D := by
    simpa only [mix,mul_sub,sum_sub_distrib,q] using
      block_load (A := fun i x => A i x - X i x) hs hne hp ht hd x hx
  unfold value dot
  rw [←sum_sub_distrib,mul_assoc]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (sum_le_card_nsmul _ _ (D*(2*V+D)) ?_) (by
    rw [card_range,nsmul_eq_mul,Nat.cast_succ])
  intro x hx
  have hi := Nat.le_of_lt_succ (mem_range.mp hx)
  let a := mix n q A x
  let b := mix n q X x
  have he : |a-b| ≤ D := err x hi
  have hu : |b| ≤ V := hv x hi
  have hh : |a+b| ≤ 2*V+D := by
    rw [abs_le] at he hu ⊢
    constructor <;> linarith only [he.1,he.2,hu.1,hu.2]
  change |a*a-b*b| ≤ _
  rw [show a*a-b*b=(a-b)*(a+b) by ring,abs_mul]
  exact mul_le_mul he hh (abs_nonneg _) ((abs_nonneg _).trans he)

end
end OptimalShift

#print axioms OptimalShift.block_sum
#print axioms OptimalShift.block_prob
#print axioms OptimalShift.block_cap
#print axioms OptimalShift.block_load
#print axioms OptimalShift.block_value
