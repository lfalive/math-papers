import JointMoment
import Mathlib

/-!
# Extending moment bounds by averaging over omitted goals

For nonnegative mandatory and external columns, the first and second
moments on any batch of length p are bounded in terms of a uniform
hypothesis for its q-element subbatches. The factors are p/q and (p/q)^2.
-/

noncomputable section
namespace SidonLists.Joint
open Finset

variable {ι Ω : Type*} [DecidableEq ι]

theorem sum_omit (b : Ω → ℝ) (z : ι → Ω → ℝ) (S : Finset ι) (x : Ω) :
    ∑ i ∈ S, hits b z (S.erase i) x =
      ((S.card : ℝ)-1) * hits b z S x + b x := by
  have h (i : ι) (hi : i ∈ S) : hits b z (S.erase i) x = hits b z S x - z i x := by
    rw [hits,hits,sum_erase_eq_sub hi]
    ring
  rw [sum_congr rfl h,sum_sub_distrib,sum_const,nsmul_eq_mul,hits]
  ring

variable [Fintype Ω]

theorem omit_bounds {b : Ω → ℝ} {z : ι → Ω → ℝ} {S : Finset ι}
    (hb : ∀ x, 0 ≤ b x) (hz : ∀ i ∈ S, ∀ x, 0 ≤ z i x) (hs : S.Nonempty) :
    (((S.card:ℝ)-1)*∑ x, hits b z S x ≤ ∑ i ∈ S, ∑ x, hits b z (S.erase i) x) ∧
    (((S.card:ℝ)-1)^2 * ∑ x, hits b z S x ^ 2 ≤
      (S.card:ℝ) * ∑ i ∈ S, ∑ x, hits b z (S.erase i) x ^ 2) := by
  have h (x : Ω) : ((S.card:ℝ)-1) * hits b z S x ≤
      ∑ i ∈ S, hits b z (S.erase i) x := by
    rw [sum_omit]
    exact le_add_of_nonneg_right (hb x)
  constructor
  · rw [mul_sum,sum_comm (s:=S)]
    exact sum_le_sum fun x _ => h x
  rw [sum_comm (s:=S),mul_sum,mul_sum]
  refine sum_le_sum ?_
  intro x _
  have hc : (1 : ℝ) ≤ S.card := by exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr hs)
  have hn : 0 ≤ hits b z S x := add_nonneg (hb x) (sum_nonneg fun i hi => hz i hi x)
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hc) hn) (h x) 2).trans
    sq_sum_le_card_mul_sum_sq

theorem extend_moments {b : Ω → ℝ} {z : ι → Ω → ℝ} {S : Finset ι}
    (hb : ∀ x, 0 ≤ b x) (hz : ∀ i ∈ S, ∀ x, 0 ≤ z i x)
    {C B : ℝ} {q : ℕ} (hq : 0 < q) (hs : q ≤ S.card)
    (hyp : ∀ T ⊆ S, T.card=q →
      (∑ x, hits b z T x) ≤ C ∧ (∑ x, hits b z T x ^ 2) ≤ B) :
    (∑ x, hits b z S x) ≤ (S.card:ℝ)/q*C ∧
      (∑ x, hits b z S x ^ 2) ≤ ((S.card:ℝ)/q)^2*B := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hs
  clear hs
  induction t generalizing S with
  | zero =>
    have h : (q:ℝ) ≠ 0 := by positivity
    simpa only [ht,Nat.add_zero,div_self h,one_pow,one_mul] using hyp S Subset.rfl ht
  | succ t ih =>
    have hm : S.card=q+t+1 := ht
    have hm' : (S.card:ℝ) = ((q+t:ℕ):ℝ)+1 := by rw [hm,Nat.cast_add,Nat.cast_one]
    have hpos : 0 < ((q+t:ℕ):ℝ) := by positivity
    have hi i (h : i ∈ S) :
        (∑ x, hits b z (S.erase i) x) ≤ ((q+t:ℕ):ℝ)/q*C ∧
        (∑ x, hits b z (S.erase i) x ^ 2) ≤ (((q+t:ℕ):ℝ)/q)^2*B := by
      have hcard : (S.erase i).card=q+t := by rw [card_erase_of_mem h,hm,Nat.add_sub_cancel]
      have e := ih (S:=S.erase i) (fun j hj => hz j (mem_of_mem_erase hj))
        (fun T hT => hyp T (hT.trans (erase_subset _ _))) hcard
      rwa [hcard] at e
    have hne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨h₁,h₂⟩ := omit_bounds hb hz hne
    rw [hm',add_sub_cancel_right] at h₁
    rw [show (S.card:ℝ)-1=((q+t:ℕ):ℝ) by rw [hm',add_sub_cancel_right]] at h₂
    constructor
    · apply le_of_mul_le_mul_left _ hpos
      refine (h₁.trans (sum_le_sum (fun i h => (hi i h).1))).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact le_of_eq (by ring)
    apply le_of_mul_le_mul_left _ (pow_pos hpos 2)
    have hn : (0:ℝ) ≤ S.card := by positivity
    refine (h₂.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i h => (hi i h).2) hn)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)

#print axioms sum_omit
#print axioms omit_bounds
#print axioms extend_moments

end SidonLists.Joint
