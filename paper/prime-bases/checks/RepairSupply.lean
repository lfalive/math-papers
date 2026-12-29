import PrivateWide

namespace RecurrentBasis.Repair

open Finset
open scoped Classical
noncomputable section

def upto (D : Set ℕ) (x : ℕ) := (range (x+1)).filter fun a => a ∈ D

def horizon (n : ℕ) := 4*(n+1)^2

def top (n : ℕ) := band (horizon n)

def risk (D : Set ℕ) (n : ℕ) := 3*(top n+1) + (upto D (horizon n)).card + 1

def radius (j : ℕ) := 2^(j/2)

def weight (D : Set ℕ) (j : ℕ) := (upto D (2*2^j)).card + 2*(j+1)

def price (D : Set ℕ) (j : ℕ) :=
  (weight D j)^2*(j+1) + 2*weight D j*(radius j+1)

def seats (A : Set ℕ) (j : ℕ) :=
  (range (2*2^j+1)).filter fun z => z ∈ A ∧ 2^j ≤ z ∧ 2*z ≤ 3*2^j

def Supply (A D : Set ℕ) : Prop :=
  ∃ J, ∀ j ≥ J, price D j < (seats A j).card

def Room (A D : Set ℕ) : Prop :=
  ∀ C : ℕ, ∃ M : ℕ, ∀ n ≥ M, Even n → ¬Sum D n →
    C*(top n+1)*risk D n ≤ (Wide.rows A n).card

def fee (r : ℕ) := 2*r+2*(width r)^4*2^(width r)

structure Growth (A D : Set ℕ) (M : ℕ) (h : ℕ → ℕ) : Prop where
  base : 20 ≤ M
  mono : Monotone h
  cap : ∀ j, h j ≤ j
  tend : ∀ p : ℕ, ∃ J : ℕ, ∀ j ≥ J, p ≤ h j
  supply : ∀ j ≥ M+10, price D j < (seats A j).card
  required : ∀ n ≥ M, Even n → ¬Sum D n →
    fee (h (top n))*(top n+1)*risk D n ≤ (Wide.rows A n).card

variable {A D : Set ℕ} {M n t j p : ℕ} {h q : ℕ → ℕ}

lemma padding (n : ℕ) : 2*n ≤ horizon n := by
  unfold horizon
  nlinarith

lemma below (n : ℕ) : band n ≤ top n :=
  band_mono (le_trans (by omega : n ≤ 2*n) (padding n))

lemma radius_large (hj : 20 ≤ j) : j ≤ radius j := by
  have hh := fifth (k := j/2) (by omega)
  unfold radius
  omega

lemma radius_band (j : ℕ) : 2^(j+1) ≤ 4*(radius j)^2 := by
  unfold radius
  rw [← pow_mul,show 4=(2:ℕ)^2 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma slow (hs : Supply A D) (hr : Room A D) (P : ℕ) :
    ∃ M h, P ≤ M ∧ Growth A D M h := by
  obtain ⟨J,hJ⟩ := hs
  obtain ⟨m,hm⟩ := hr (fee 0)
  let M := m + J + 20 + P
  let ready (k t : ℕ) := ∀ n ≥ M, Even n → ¬Sum D n → k ≤ top n →
      fee t*(top n+1)*risk D n ≤ (Wide.rows A n).card
  let h (k : ℕ) := Nat.findGreatest (ready k) k
  have hM : m ≤ M := by unfold M; omega
  have hel (k : ℕ) : ready k (h k) :=
    Nat.findGreatest_spec (P := ready k) (Nat.zero_le _) (fun n hn he hno _ =>
      hm n (hM.trans hn) he hno)
  refine ⟨M,h,Nat.le_add_left _ _,?_,?_,fun k => Nat.findGreatest_le k,?_,?_,?_⟩
  · unfold M
    omega
  · intro i j hij
    refine Nat.le_findGreatest (P := ready j)
      ((Nat.findGreatest_le (P := ready i) i).trans hij) ?_
    exact fun n hn he hno hk => hel i n hn he hno (hij.trans hk)
  · intro p
    obtain ⟨L,hL⟩ := hr (fee p)
    refine ⟨horizon L+p+1,fun k hk => Nat.le_findGreatest (P := ready k) (by omega) ?_⟩
    intro n _ he hno hkn
    have hn : L ≤ n := by
      by_contra! hlt
      have hh : horizon n ≤ horizon L :=
        Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) _)
      have hb : top n ≤ horizon n := Nat.log_le_self 2 (horizon n)
      omega
    exact hL n hn he hno
  · intro j hj
    exact hJ j (by unfold M at hj; omega)
  exact fun n hn he hno => hel _ n hn he hno le_rfl

end
end RecurrentBasis.Repair
