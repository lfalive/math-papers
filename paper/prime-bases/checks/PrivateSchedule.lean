import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RecurrentBasis

open Finset
open scoped Classical
noncomputable section

def band (n : ℕ) : ℕ := Nat.log 2 n

def row (A : Set ℕ) (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun x => x ∈ A ∧ n-x ∈ A ∧ x ≤ n-x ∧ n ≤ 4*x

def Rich (A : Set ℕ) : Prop :=
  ∀ C : ℕ, ∃ M : ℕ, ∀ n ≥ M, Even n → C * (band n + 4) ≤ (row A n).card

def width (r : ℕ) : ℕ := 2 + 12*r

def price (r : ℕ) : ℕ := 40*r + 10 + 2*(width r)^2*2^(width r)

structure Growth (A : Set ℕ) (M : ℕ) (h : ℕ → ℕ) : Prop where
  base : 10 ≤ M
  mono : Monotone h
  cap : ∀ k, h k ≤ k
  tend : ∀ p : ℕ, ∃ J : ℕ, ∀ j ≥ J, p ≤ h j
  big : ∀ n ≥ M, Even n →
    price (h (band n + 3)) * (band n + 4) ≤ (row A n).card

variable {A : Set ℕ} {M : ℕ} {h : ℕ → ℕ}

lemma slow (ha : Rich A) (P : ℕ) : ∃ M h, P ≤ M ∧ Growth A M h := by
  obtain ⟨m,hm⟩ := ha (price 0)
  let M := m + 10 + P
  let ready (k t : ℕ) := ∀ n ≥ M, Even n → k ≤ band n + 3 →
      price t * (band n + 4) ≤ (row A n).card
  let h (k : ℕ) := Nat.findGreatest (ready k) k
  have hs (k : ℕ) : ready k (h k) :=
    Nat.findGreatest_spec (P := ready k) (Nat.zero_le _) (fun n hn he _ =>
      hm n (le_trans (show m ≤ M by unfold M; omega) hn) he)
  refine ⟨M,h,Nat.le_add_left _ _,?_,?_,fun k => Nat.findGreatest_le k,?_,?_⟩
  · unfold M
    omega
  · intro i j hij
    refine Nat.le_findGreatest (P := ready j)
      ((Nat.findGreatest_le (P := ready i) i).trans hij) ?_
    exact fun n hn he hk => hs i n hn he (hij.trans hk)
  · intro p
    obtain ⟨P,hP⟩ := ha (price p)
    refine ⟨P+p+3,fun k hk => Nat.le_findGreatest (P := ready k) (by omega) ?_⟩
    intro n _ he hkn
    have hb : band n ≤ n := Nat.log_le_self _ _
    exact hP n (by omega) he
  exact fun n hn he => hs _ n hn he le_rfl

lemma band_pow (k : ℕ) : band (2^k) = k := Nat.log_pow (by decide) _

lemma band_hi (n : ℕ) : n < 2^(band n+1) :=
  Nat.lt_pow_succ_log_self (by decide) n

lemma band_lo {n : ℕ} (hn : 0 < n) : 2^band n ≤ n :=
  Nat.pow_log_le_self _ hn.ne'

lemma band_mono {m n : ℕ} (h : m ≤ n) : band m ≤ band n :=
  Nat.log_mono_right h

lemma fifth {k : ℕ} (hk : 10 ≤ k) : 4*k < 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ]
    omega

structure Choice (A : Set ℕ) (k a b z : ℕ) : Prop where
  mem : z ∈ A
  lo : 2^k ≤ z
  hi : 2*z ≤ 3*2^k
  avoid : ∀ u ∈ ({a,b} : Finset ℕ), ∀ v ∈ ({a,b} : Finset ℕ),
    ∀ p ≤ k, z+p ≠ u+v

lemma chooseOne (hg : Growth A M h) {k : ℕ} (hk : M+10 ≤ k) (a b : ℕ) :
    ∃ z, Choice A k a b z := by
  let N := 2^k
  let P := ({a,b} : Finset ℕ)
  let W := ((P ×ˢ P) ×ˢ range (k+1)).image fun w => 2*N + w.2 - (w.1.1+w.1.2)
  have hp : P.card ≤ 2 := by
    have hx := card_insert_le a ({b} : Finset ℕ)
    simpa using hx
  have hw : W.card ≤ 4*(k+1) := by
    apply card_image_le.trans
    rw [card_product,card_product,card_range]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hp hp)
  have hN : k < N := Nat.lt_pow_self (by decide)
  have hh := hg.big (2*N) (by omega) (even_two_mul _)
  have hb : band (2*N) = k+1 := by
    rw [mul_comm,← pow_succ]
    exact band_pow _
  rw [hb] at hh
  have hc : 10 * (k+1+4) ≤ (row A (2*N)).card := by
    apply le_trans _ hh
    exact Nat.mul_le_mul_right _ (by unfold price; omega)
  obtain ⟨x,hx,hout⟩ := exists_mem_notMem_of_card_lt_card
    (s := W) (t := row A (2*N)) (by omega)
  obtain ⟨hx0,_,ha,hx1,hx2⟩ := mem_filter.mp hx
  have hx3 := mem_range.mp hx0
  refine ⟨2*N-x,ha,?_,?_,?_⟩
  · change N ≤ _
    omega
  · change _ ≤ 3*N
    omega
  intro u hu v hv p hp he
  apply hout
  refine mem_image.mpr ⟨((u,v),p),mem_product.mpr
    ⟨mem_product.mpr ⟨hu,hv⟩,mem_range.mpr (by omega)⟩,?_⟩
  change 2*N+p-(u+v)=x
  omega

def keys (hg : Growth A M h) (k : ℕ) : ℕ :=
  if hk : M+10 ≤ k then
    Classical.choose (chooseOne hg hk (keys hg (k-1)) (keys hg (k-2)))
  else 0
termination_by k
decreasing_by all_goals omega

structure Schedule (A : Set ℕ) (M : ℕ) (h q : ℕ → ℕ) : Prop extends Growth A M h where
  key : ∀ k ≥ M+10, Choice A k (q (k-1)) (q (k-2)) (q k)

theorem setup (ha : Rich A) (P : ℕ) : ∃ M h q, P ≤ M ∧ Schedule A M h q := by
  obtain ⟨M,h,hp,hg⟩ := slow ha P
  refine ⟨M,h,keys hg,hp,hg,fun k hk => ?_⟩
  have e : keys hg k = Classical.choose (chooseOne hg hk (keys hg (k-1)) (keys hg (k-2))) := by
    conv => lhs; rw [keys,dite_eq_left hk]
  rw [e]
  exact Classical.choose_spec _

end
end RecurrentBasis
