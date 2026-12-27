import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two simultaneous exponential estimates for selecting exceptional rows.
The states may encode the complete history. The first scores are total
charges and the second are estimates for future individual proposals.
All hypotheses are local, including the test for the next legal move. -/

noncomputable section
namespace SingerLift
open Finset Real

variable {A I J S : Type*}

def potential (s : Finset I) (f : I → ℝ) : ℝ := ∑ i ∈ s, exp (f i)

lemma coord {s : Finset I} {i : I} (hi : i ∈ s) (f : I → ℝ) :
    exp (f i) ≤ potential s f :=
  single_le_sum (f := fun j => exp (f j)) (fun _ _ => (exp_pos _).le) hi

lemma positive (s : Finset I) (f : I → ℝ) : 0 ≤ potential s f :=
  sum_nonneg (fun _ _ => (exp_pos _).le)

lemma slope {u H : ℝ} (ha : 0 ≤ u) (hb : u ≤ H) :
    exp u ≤ 1 + exp H * u := by
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg u) (exp_pos u).le
  rw [← Real.exp_add, add_neg_cancel, exp_zero] at h
  nlinarith only [h, mul_le_mul_of_nonneg_right (exp_le_exp.mpr hb) ha]

/-- An increment with a hard bound and a first moment bound. -/
def Budget (w : Finset A) (f : A → ℝ) (H e : ℝ) : Prop :=
  (∀ x ∈ w, 0 ≤ f x ∧ f x ≤ H) ∧
  exp H * (∑ x ∈ w, f x) ≤ (w.card : ℝ) * e

lemma pay {w : Finset A} {f : A → ℝ} {H e : ℝ} (h : Budget w f H e) (z : ℝ) :
    (∑ x ∈ w, exp (z + f x)) ≤ (w.card : ℝ) * (exp e * exp z) := by
  simp only [exp_add, ← mul_sum]
  have h1 : (∑ x ∈ w, exp (f x)) ≤ ∑ x ∈ w, (1 + exp H * f x) :=
    sum_le_sum (fun x hx => slope (h.1 x hx).1 (h.1 x hx).2)
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at h1
  have h2 : (∑ x ∈ w, exp (f x)) ≤ (w.card : ℝ) * exp e := by
    nlinarith only [h1, h.2, mul_le_mul_of_nonneg_left (Real.add_one_le_exp e)
      (show (0 : ℝ) ≤ w.card by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_left h2 (exp_pos z).le) (by apply le_of_eq; ring)

lemma pay_all (s : Finset I) {w : Finset A} (f : I → ℝ) (g : A → I → ℝ)
    {H e : ℝ} (h : ∀ i ∈ s, Budget w (fun x => g x i - f i) H e) :
    (∑ x ∈ w, potential s (g x)) ≤ (w.card : ℝ) * (exp e * potential s f) := by
  unfold potential
  rw [sum_comm, mul_sum, mul_sum]
  apply sum_le_sum
  intro i hi
  simpa only [add_sub_cancel] using pay (h i hi) (f i)


lemma pick {w : Finset A} (hw : w.Nonempty) (f : A → ℝ) (r : ℝ)
    (h : (∑ x ∈ w, f x) ≤ (w.card : ℝ) * r) : ∃ x ∈ w, f x ≤ r := by
  by_contra! hn
  have ht : (∑ _x ∈ w, r) < ∑ x ∈ w, f x :=
    sum_lt_sum_of_nonempty hw hn
  rw [sum_const, nsmul_eq_mul] at ht
  exact (not_lt.mpr h) ht

def both (s : Finset I) (t : Finset J) (f : S → I → ℝ) (g : S → J → ℝ) (z : S) :=
  potential s (f z) + potential t (g z)

theorem move (s : Finset I) (t : Finset J)
    (f : S → I → ℝ) (g : S → J → ℝ) (z : S)
    (w : Finset A) (next : A → S) (H K e : ℝ) (hw : w.Nonempty)
    (ha : ∀ i ∈ s, Budget w (fun x => f (next x) i - f z i) H e)
    (hb : ∀ j ∈ t, Budget w (fun x => g (next x) j - g z j) K e) :
    ∃ x ∈ w, both s t f g (next x) ≤ exp e * both s t f g z := by
  apply pick hw (fun x => both s t f g (next x))
  unfold both
  rw [sum_add_distrib, mul_add, mul_add]
  exact add_le_add
    (pay_all s (f z) (fun x => f (next x)) ha)
    (pay_all t (g z) (fun x => g (next x)) hb)

def Capped (s : Finset I) (t : Finset J)
    (f : S → I → ℝ) (g : S → J → ℝ) (R : ℝ) (z : S) : Prop :=
  (∀ i ∈ s, f z i ≤ R) ∧ (∀ j ∈ t, g z j ≤ R)

lemma caps {s : Finset I} {t : Finset J} {f : S → I → ℝ} {g : S → J → ℝ}
    {R : ℝ} {z : S} (h : both s t f g z ≤ exp R) : Capped s t f g R z := by
  constructor
  · intro i hi
    apply exp_le_exp.mp
    exact (coord hi (f z)).trans ((le_add_of_nonneg_right (positive t (g z))).trans h)
  · intro j hj
    apply exp_le_exp.mp
    exact (coord hj (g z)).trans ((le_add_of_nonneg_left (positive s (f z))).trans h)

/-- Each transition is legal, and both types of score obey the cap at
all times, even when the offered choices depend on earlier ones. -/
inductive Route (w : ℕ → S → Finset A) (next : ℕ → S → A → S)
    (ok : S → Prop) (start : S) : ℕ → S → Prop
  | init (h : ok start) : Route w next ok start 0 start
  | more {n : ℕ} {z : S} {x : A} (past : Route w next ok start n z)
      (hx : x ∈ w n z) (h : ok (next n z x)) :
      Route w next ok start (n+1) (next n z x)

theorem select (s : Finset I) (t : Finset J) (f : S → I → ℝ) (g : S → J → ℝ)
    (w : ℕ → S → Finset A) (next : ℕ → S → A → S)
    (start : S) (valid : ℕ → S → Prop) (r : ℕ)
    (H K e B R : ℝ) (he : 0 ≤ e) (hR : B + r*e ≤ R)
    (init : valid 0 start) (h0 : both s t f g start ≤ exp B)
    (localStep : ∀ n < r, ∀ z, valid n z → Capped s t f g R z →
      (w n z).Nonempty ∧ (∀ x ∈ w n z, valid (n+1) (next n z x)) ∧
      (∀ i ∈ s, Budget (w n z) (fun x => f (next n z x) i - f z i) H e) ∧
      (∀ j ∈ t, Budget (w n z) (fun x => g (next n z x) j - g z j) K e)) :
    ∃ z, Route w next (Capped s t f g R) start r z ∧ valid r z ∧ Capped s t f g R z := by
  have key : ∀ n ≤ r, ∃ z, Route w next (Capped s t f g R) start n z ∧
      valid n z ∧ Capped s t f g R z ∧ both s t f g z ≤ exp (B+n*e) := by
    intro n hn
    induction n with
    | zero =>
      have hBR : B ≤ R :=
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg r) he)).trans hR
      have h := caps (h0.trans (exp_le_exp.mpr hBR))
      exact ⟨start, .init h, init, h, by simpa only [Nat.cast_zero, zero_mul, add_zero] using h0⟩
    | succ n ih =>
      obtain ⟨z,hz,hv,hc,hb⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨hw,hnv,ha,hg⟩ := localStep n hn z hv hc
      obtain ⟨x,hx,hu⟩ := move s t f g z (w n z) (next n z) H K e hw ha hg
      have h' : both s t f g (next n z x) ≤ exp (B + (↑(n+1) : ℝ)*e) := by
        refine hu.trans ((mul_le_mul_of_nonneg_left hb (exp_pos e).le).trans ?_)
        rw [← exp_add, Nat.cast_succ]
        apply le_of_eq
        congr 1
        ring
      have le : B + (↑(n+1) : ℝ)*e ≤ R := by
        exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) he) _) hR
      have c' := caps (h'.trans (exp_le_exp.mpr le))
      exact ⟨_, .more hz hx c', hnv x hx, c', h'⟩
  obtain ⟨z,hz,hv,hc,_⟩ := key r le_rfl
  exact ⟨z,hz,hv,hc⟩

/-- Convert raw increment bounds to an exponential budget. -/
theorem charge {w : Finset A} (u v : A → ℝ) (a H e : ℝ) (ha : 0 ≤ a)
    (inc : ∀ x ∈ w, 0 ≤ v x - u x ∧ a * (v x - u x) ≤ H)
    (avg : exp H * a * (∑ x ∈ w, (v x - u x)) ≤ (w.card : ℝ) * e) :
    Budget w (fun x => a*v x - a*u x) H e := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [← mul_sub]
    exact ⟨mul_nonneg ha (inc x hx).1, (inc x hx).2⟩
  · simpa only [← mul_sub, ← mul_sum, mul_assoc] using avg

/-- At 7L the forecast uses less than one third of a step, and
the accumulated charges use less than one half of the local lemma allowance. -/
theorem forecast {L z u : ℝ} (hL : 0 < L)
    (hz : 500*L*z ≤ 7*L) (hu : 30000*L^2*u ≤ 7*L) :
    z ≤ 7/500 ∧ z < 1/32 ∧ u < 1/(3000*L) := by
  have h : z ≤ 7/500 := by
    apply le_of_mul_le_mul_left _ hL
    linarith only [hz]
  refine ⟨h, by linarith only [h], ?_⟩
  apply (lt_div_iff₀ (by positivity : 0 < 3000*L)).mpr
  apply lt_of_mul_lt_mul_left _ hL.le
  linarith only [hu, hL]

#print axioms move
#print axioms charge
#print axioms select
#print axioms forecast
end SingerLift
