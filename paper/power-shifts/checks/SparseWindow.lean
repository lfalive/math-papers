import SparseEnergy
import Mathlib.Tactic.Positivity
namespace SparseTransfer
open Finset

def budget (J k : ℕ) := (J:ℝ)^2 * (1+2*((k:ℝ)+1)^3)

lemma log_cost {J k : ℕ} (h : J^2 ≤ 2^k) : divisorCost J ≤ budget J k := by
  have hp : 0 ≤ harmonic (J^2) := sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have ht := pow_le_pow_left₀ hp ((harmonic_mono h).trans (dyadic k)) 3
  refine (no_divisors J).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  linarith only [ht]

variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]
variable {J : ℕ} (φ : ℕ →+ G)

omit [Fintype G] in
lemma gap_id {x : G} (hx : x ∈ gaps (squares φ J)) :
    ∃ a b : ℕ, a ≤ J^2 ∧ b ≤ J^2 ∧ x = φ a - φ b := by
  obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hx
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  exact ⟨i^2,j^2,Nat.pow_le_pow_left (mem_Icc.mp hi).2 2,
    Nat.pow_le_pow_left (mem_Icc.mp hj).2 2,rfl⟩

omit [Fintype G] in
lemma gaps_sub :
    gaps (gaps (squares φ J)) ⊆
      (range (2*J^2+1)).image φ ∪ (range (2*J^2+1)).image (fun i => -φ i) := by
  intro x hx
  obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hx
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  obtain ⟨a,b,ha,hb,rfl⟩ := gap_id φ hu
  obtain ⟨c,d,hc,hd,rfl⟩ := gap_id φ hv
  have he : φ a - φ b - (φ c - φ d) = φ (a+d) - φ (b+c) := by
    rw [map_add,map_add,sub_sub_eq_add_sub,sub_add_eq_add_sub,sub_sub]
  change φ a - φ b - (φ c - φ d) ∈ _
  rw [he]
  rcases le_total (b+c) (a+d) with h|h
  · apply mem_union_left
    exact mem_image.mpr ⟨a+d-(b+c),mem_range.mpr (by omega), by
      rw [eq_sub_iff_add_eq,←map_add,Nat.sub_add_cancel h]⟩
  apply mem_union_right
  exact mem_image.mpr ⟨b+c-(a+d),mem_range.mpr (by omega),by
    rw [neg_eq_iff_eq_neg,neg_sub,eq_sub_iff_add_eq,←map_add,Nat.sub_add_cancel h]⟩

def total (J : ℕ) (u : G → ℝ) := ∑ h ∈ range (2*J^2+1), |corr u (φ h)|

lemma sum_window (J : ℕ) (u : G → ℝ) :
    ∑ t ∈ gaps (gaps (squares φ J)), |corr u t| ≤ 2*total φ J u := by
  rw [two_mul]
  refine (sum_le_sum_of_subset_of_nonneg (gaps_sub φ)
    (fun _ _ _ => abs_nonneg _)).trans ?_
  refine (union_bound _ _ _ (fun _ => abs_nonneg _)).trans (add_le_add
    (sum_image_le_of_nonneg fun _ _ => abs_nonneg _) ?_)
  refine (sum_image_le_of_nonneg (fun _ _ => abs_nonneg _)).trans ?_
  simp only [reflect,total,le_refl]

theorem sparse_square {k : ℕ} (h : J^2 ≤ 2^k) (hin : Faithful φ J) (g u : G → ℝ) :
    (∑ j ∈ Icc 1 J, |response g u (φ (j^2))|)^4 ≤
      energy g ^ 2 * energy u * (budget J k * (2*total φ J u)) := by
  refine (square_bound φ hin u g).trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (sq_nonneg _) (energy_pos _)))
  exact mul_le_mul (log_cost h) (sum_window φ J u)
    (sum_nonneg fun _ _ => abs_nonneg _) (by unfold budget; positivity)

#print axioms gaps_sub
#print axioms sparse_square
end SparseTransfer
