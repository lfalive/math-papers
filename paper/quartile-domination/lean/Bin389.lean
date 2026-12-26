import Erase389

/-! Binomial evaluation on a subset whose inclusion moments factor. -/
open Finset
namespace WoW389.Lottery
noncomputable section

def pmf (p : ℝ) (d k : ℕ) := (d.choose k:ℝ)*p^k*(1-p)^(d-k)
def bin (p : ℝ) (d : ℕ) (f : ℕ → ℝ) := ∑ k ∈ range (d+1), pmf p d k * f k
def shift (f : ℕ → ℝ) := fun k => f (k+1)

theorem bin_zero (p : ℝ) (f : ℕ → ℝ) : bin p 0 f = f 0 := by simp [bin,pmf]

theorem bin_succ (p : ℝ) (d : ℕ) (f : ℕ → ℝ) :
    bin p (d+1) f = (1-p)*bin p d f + p*bin p d (shift f) := by
  have h : ∀ k ∈ range (d+1), pmf p (d+1) (k+1) * f (k+1) =
      (1-p)*(pmf p d (k+1) * f (k+1)) + p*(pmf p d k * shift f k) := by
    intro k hk
    have hl := Nat.le_of_lt_succ (mem_range.mp hk)
    unfold pmf shift
    rw [Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub,pow_succ p]
    rcases hl.eq_or_lt with rfl|hc
    · simp; ring
    · rw [show d-k = d-(k+1)+1 by omega,pow_succ]
      ring
  have he : ∑ k ∈ range (d+1), pmf p d (k+1)*f (k+1) + pmf p d 0 * f 0 = bin p d f := by
    rw [bin,sum_range_succ (fun k => pmf p d (k+1)*f (k+1)),sum_range_succ']
    simp [pmf]
  have h0 : pmf p (d+1) 0 * f 0 = (1-p)*(pmf p d 0 * f 0) := by
    simp [pmf,pow_succ]
    ring
  rw [bin,sum_range_succ',sum_congr rfl h,sum_add_distrib,← mul_sum,← mul_sum,h0,← he]
  unfold bin
  ring

theorem bin_mono {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (d : ℕ) {f g : ℕ → ℝ}
    (h : ∀ k, f k ≤ g k) : bin p d f ≤ bin p d g := by
  have h0 := hp.1
  have h1 := sub_nonneg.mpr hp.2
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (by unfold pmf; positivity)

theorem bin_anti {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) {f : ℕ → ℝ} (h : Antitone f) :
    Antitone (fun d => bin p d f) := by
  apply antitone_nat_of_succ_le
  intro d
  change bin p (d+1) f ≤ bin p d f
  rw [bin_succ]
  have he : bin p d (shift f) ≤ bin p d f :=
    bin_mono hp d fun k => h (Nat.le_succ k)
  linarith only [mul_le_mul_of_nonneg_left he hp.1]

theorem bin_sub (p : ℝ) (d : ℕ) (f g : ℕ → ℝ) :
    bin p d (fun k => f k - g k) = bin p d f - bin p d g := by
  simp only [bin,mul_sub,sum_sub_distrib]

theorem bin_mix (p r s : ℝ) (d : ℕ) (f g : ℕ → ℝ) :
    bin p d (fun k => r*f k+s*g k) = r*bin p d f + s*bin p d g := by
  simp only [bin,mul_add,sum_add_distrib,mul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {V : Type} [DecidableEq V]

def hits (A X : Finset V) := (A ∩ X).card

theorem hits_stable {A B : Finset V} (h : A ⊆ B) (X : Finset V) :
    hits A (B ∩ X) = hits A X := by rw [hits,hits,← inter_assoc,inter_eq_left.mpr h]

theorem hits_more {A : Finset V} {u : V} (hu : u ∉ A) (X : Finset V) :
    hits (insert u A) X = if u ∈ X then hits A X + 1 else hits A X := by
  unfold hits
  by_cases h : u ∈ X
  · rw [ite_eq_left h,show insert u A ∩ X = insert u (A ∩ X) by ext; simp; grind]
    exact card_insert_of_notMem (by simp [hu])
  · rw [ite_eq_right h,show insert u A ∩ X = A ∩ X by ext; simp; grind]

theorem hits_expand (L : Lin V) {A : Finset V} {u : V} (hu : u ∉ A) (f : ℕ → ℝ) :
    L (fun X => f (hits (insert u A) X)) =
      L (fun X => f (hits A X)) +
      given L u (fun X => shift f (hits A X) - f (hits A X)) := by
  rw [given_apply,← add]
  congr 1
  funext X
  rw [hits_more hu]
  by_cases h : u ∈ X <;> simp [ind,h,shift]

theorem indep_on {L : Lin V} {A : Finset V} {p : ℝ} {u : V}
    (h : ∀ U ⊆ A, mom L (insert u U) = p * mom L U)
    (f : Finset V → ℝ) (hf : ∀ X, f (A ∩ X) = f X) :
    L (fun X => ind (u ∈ X)*f X) = p * L f := by
  change given L u f = (p • L) f
  exact determined (fun U hU => by rw [mom_given,h U hU]; rfl) f hf

theorem bin_avg {L : Lin V} {A : Finset V} {p : ℝ}
    (h : ∀ U ⊆ A, mom L U = p^U.card)
    (f : ℕ → ℝ) : L (fun X => f (hits A X)) = bin p A.card f := by
  induction A using Finset.induction_on generalizing f with
  | empty =>
    have he := h ∅ (by simp)
    rw [zero_mom,card_empty,pow_zero] at he
    simp only [hits,empty_inter,card_empty,const,he,mul_one,bin_zero]
  | @insert u A hu ih =>
    have hs := subset_insert u A
    have he : ∀ U ⊆ A, mom L (insert u U) = p * mom L U := by
      intro U hU
      rw [h _ (insert_subset_insert u hU),h _ (hU.trans hs),
        card_insert_of_notMem (fun hx => hu (hU hx)),pow_succ']
    have hi := ih fun U hU => h U (hU.trans hs)
    rw [hits_expand _ hu,given_apply,indep_on he _ (by
      intro X; simp only [hits_stable (Subset.refl A)]),sub,hi,hi,card_insert_of_notMem hu,bin_succ]
    ring

#print axioms bin_avg
end
end WoW389.Lottery
