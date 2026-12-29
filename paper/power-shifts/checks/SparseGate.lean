import SparsePrime
namespace SparseTransfer
open Finset
variable {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]

theorem majority {J : ℕ} (ok : ℕ → Prop) [DecidablePred ok] (v : ℕ → ℝ)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 J) (hm : 3*J ≤ 4*S.card)
    {D : ℝ} (hd : 0 ≤ D) (hb : (∑ j ∈ Icc 1 J, |v j|)^4 < (J*D/4)^4)
    (hg : ∀ j ∈ S, ¬ok j → D ≤ |v j|) :
    J < 2*((Icc 1 J).filter ok).card := by
  by_contra! no
  let T := S.filter fun j => ¬ok j
  have ht : T ⊆ Icc 1 J := (filter_subset _ _).trans hs
  have h₁ := card_le_card (filter_subset_filter ok hs)
  have h₂ := card_filter_add_card_filter_not (s:=S) ok
  have hn : J ≤ 4*T.card := by unfold T;omega
  have h₃ : J*D/4 ≤ ∑ j ∈ Icc 1 J, |v j| := by
    calc
      _ ≤ ∑ _ ∈ T, D := by
        rw [sum_const,nsmul_eq_mul]
        have h₄ := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hn) hd
        rw [Nat.cast_mul,Nat.cast_ofNat] at h₄
        linarith only [h₄]
      _ ≤ ∑ j ∈ T, |v j| := sum_le_sum fun j hj => hg j (mem_filter.mp hj).1 (mem_filter.mp hj).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => abs_nonneg _
  exact (not_lt_of_ge (pow_le_pow_left₀ (by positivity) h₃ 4)) hb

variable (e : ℕ →+ G) {n J k : ℕ} (m : G → ℝ)
def estimate (n J j : ℕ) := response (ind (column e n J)) m (twice e (j^2))
def residual (n J : ℕ) (x : G) := ind (primesIn e n J) x - m x
def smallError (n J k : ℕ) (D : ℝ) :=
  energy (ind (column e n J)) ^ 2 * energy (residual e m n J) *
    (budget J k * (2*total (twice e) J (residual e m n J))) < (J*D/4)^4

theorem pass (he : embeds e n J) (hk : J^2 ≤ 2^k) {D : ℝ} (hd : 0 ≤ D)
    (hb : smallError e m n J k D) (S : Finset ℕ) (hs : S ⊆ Icc 1 J) (hm : 3*J ≤ 4*S.card)
    (ok : ℕ → Prop) [DecidablePred ok]
    (hg : ∀ j ∈ S, ¬ok j → D ≤ |(rep (n+j^2):ℝ)-estimate e m n J j|) :
    J < 2*((Icc 1 J).filter ok).card := by
  let g := ind (column e n J)
  let u := residual e m n J
  have hx := sparse_square (twice e) hk (faithful_double e he) g u
  refine majority ok (fun j => response g u (twice e (j^2))) S hs hm hd
    (lt_of_le_of_lt hx hb) ?_
  intro j hj hh
  have hid : response g u (twice e (j^2)) = (rep (n+j^2):ℝ)-estimate e m n J j := by
    rw [← prime_response e he (mem_Icc.mp (hs hj)).2]
    simp only [g,u,residual,estimate,response,mul_sub,sum_sub_distrib]
  rw [hid]
  exact hg _ hj hh

#print axioms majority
#print axioms pass
end SparseTransfer
