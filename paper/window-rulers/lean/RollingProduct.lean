import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped Classical
noncomputable section
namespace Rolling

variable {ι κ H G : Type}

def collision (S : Finset ι) (f : ι → G) :=
  ∑ i ∈ S, (S.filter fun j => f j = f i).card

def productHits [CommGroup G] (S : Finset ι) (f : ι → G) (z : G) :=
  ∑ i ∈ S, (S.filter fun j => f i * f j = z).card

lemma fibers [Fintype G] (S : Finset ι) (f : ι → G) (g : G → ℕ) :
    ∑ i ∈ S, g (f i) = ∑ a : G, (S.filter fun j => f j = a).card * g a := by
  rw [← sum_fiberwise S f (fun i => g (f i))]
  apply sum_congr rfl
  intro a _
  rw [← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun i hi => congrArg g (mem_filter.mp hi).2

/-- Two independent copies of the same random product give point masses
bounded by the collision probability of one copy. Counts include order. -/
theorem flatten [CommGroup G] [Fintype G] (S : Finset ι) (f : ι → G) (z : G) :
    productHits S f z ≤ collision S f := by
  let n (a : G) := (S.filter fun j => f j = a).card
  let t (a : G) := a⁻¹*z
  have ht : Function.Involutive t := by
    intro a
    simp [t, mul_comm]
  have hc : collision S f = ∑ a, n a * n a := fibers S f n
  have hh : productHits S f z = ∑ a, n a * n (t a) := by
    refine Eq.trans ?_ (fibers S f (fun a => n (t a)))
    unfold productHits
    apply sum_congr rfl
    intro i _
    have h (j : ι) : f i*f j = z ↔ f j = t (f i) := by
      simp [t, eq_inv_mul_iff_mul_eq]
    simp [n,h]
  have hr : ∑ a, n (t a) * n (t a) = ∑ a, n a * n a :=
    Fintype.sum_bijective t ht.bijective _ _ (fun _ => rfl)
  have hm : ∑ a, 2 * (n a * n (t a)) ≤
      ∑ a, (n a * n a + n (t a) * n (t a)) := by
    apply sum_le_sum
    intro a _
    nlinarith [sq_nonneg ((n a : ℤ) - (n (t a) : ℤ))]
  rw [← mul_sum,sum_add_distrib,hr,← hh,← hc] at hm
  omega

/-- Each distinct pair of integer products is congruent for at most E
of the moduli. Exact product coincidences have fibre size at most U. -/
theorem pick_modulus {G : κ → Type} {S : Finset ι} {P : Finset κ}
    {U E : ℕ} (hP : P.Nonempty) (v : ι → H) (f : ∀ p, ι → G p)
    (hv : ∀ i ∈ S, (S.filter fun j => v j = v i).card ≤ U)
    (hp : ∀ i ∈ S, ∀ j ∈ S, v j ≠ v i →
      (P.filter fun p => f p j = f p i).card ≤ E) :
    ∃ p ∈ P, P.card * collision S (f p) ≤ S.card * (U*P.card + S.card*E) := by
  have hi (i : ι) (h : i ∈ S) :
      ∑ p ∈ P, (S.filter fun j => f p j = f p i).card ≤ U*P.card + S.card*E := by
    simp_rw [card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ j ∈ S, ((if v j = v i then P.card else 0) + E) := by
        apply sum_le_sum
        intro j hj
        rw [← card_filter]
        by_cases he : v j = v i
        · rw [ite_eq_left he]
          exact (card_filter_le _ _).trans (Nat.le_add_right _ _)
        rw [ite_eq_right he, zero_add]
        exact hp i h j hj he
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hv i h)) _
  have hs : ∑ p ∈ P, collision S (f p) ≤ S.card * (U*P.card + S.card*E) := by
    unfold collision
    rw [sum_comm]
    exact (sum_le_sum hi).trans_eq (by rw [sum_const, smul_eq_mul])
  by_contra! h
  have hn := sum_lt_sum_of_nonempty hP h
  rw [sum_const, smul_eq_mul, ← mul_sum] at hn
  exact hn.not_ge (Nat.mul_le_mul_left P.card hs)

/-- One modulus works for all target values and all identically
distributed blocks. No independence between adjacent blocks is needed. -/
theorem product_bound {G : κ → Type} [∀ p, CommGroup (G p)] [∀ p, Fintype (G p)]
    {S : Finset ι} {P : Finset κ} {U E : ℕ} (hP : P.Nonempty)
    (v : ι → H) (f : ∀ p, ι → G p)
    (hv : ∀ i ∈ S, (S.filter fun j => v j = v i).card ≤ U)
    (hp : ∀ i ∈ S, ∀ j ∈ S, v j ≠ v i →
      (P.filter fun p => f p j = f p i).card ≤ E) :
    ∃ p ∈ P, ∀ z : G p,
      P.card * productHits S (f p) z ≤ S.card * (U*P.card + S.card*E) := by
  obtain ⟨p, ht, he⟩ := pick_modulus hP v f hv hp
  exact ⟨p, ht, fun z => (Nat.mul_le_mul_left _ (flatten S (f p) z)).trans he⟩

end Rolling
