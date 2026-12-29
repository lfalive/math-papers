import PrivateSchedule

namespace RecurrentBasis.Wide

open Finset
open scoped Classical
noncomputable section

def rows (A : Set ℕ) (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun x => x ∈ A ∧ n-x ∈ A ∧ x ≤ n-x

def Abundant (A : Set ℕ) : Prop :=
  ∀ C : ℕ, ∃ M : ℕ, ∀ n ≥ M, Even n → C * (band n + 6)^2 ≤ (rows A n).card

def fee (r : ℕ) : ℕ := 200 + 40*r + 2*(width r)^4*2^(width r)

structure Growth (A : Set ℕ) (M : ℕ) (h : ℕ → ℕ) : Prop where
  base : 10 ≤ M
  mono : Monotone h
  cap : ∀ k, h k ≤ k
  tend : ∀ p : ℕ, ∃ J : ℕ, ∀ j ≥ J, p ≤ h j
  big : ∀ n ≥ M, Even n →
    fee (h (band n + 5)) * (band n + 6)^2 ≤ (rows A n).card

variable {A : Set ℕ} {M k n z : ℕ} {h : ℕ → ℕ}

lemma slow (ha : Abundant A) (P : ℕ) : ∃ M h, P ≤ M ∧ Growth A M h := by
  obtain ⟨m,hm⟩ := ha (fee 0)
  let M := m + 10 + P
  let ready (k t : ℕ) := ∀ n ≥ M, Even n → k ≤ band n + 5 →
      fee t * (band n + 6)^2 ≤ (rows A n).card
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
    obtain ⟨P,hP⟩ := ha (fee p)
    refine ⟨P+p+5,fun k hk => Nat.le_findGreatest (P := ready k) (by omega) ?_⟩
    intro n _ he hkn
    have hb : band n ≤ n := Nat.log_le_self _ _
    exact hP n (by omega) he
  exact fun n hn he => hs _ n hn he le_rfl

lemma reserve (hg : Growth A M h) (hk : M+10 ≤ k) (hl : 2^k ≤ n) (he : Even n) :
    100*(k+1) < (rows A n).card := by
  have hh : k < 2^k := Nat.lt_pow_self (by decide)
  have hb := band_mono hl
  rw [band_pow] at hb
  have ht := hg.big n (by omega) he
  have hu : 200 * (band n+6) ≤ (rows A n).card := by
    apply le_trans _ ht
    apply Nat.mul_le_mul
    · unfold fee
      omega
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  omega

lemma room {k : ℕ} (hk : 10 ≤ k) : 16*k < 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ]
    omega

def early (A : Set ℕ) (k : ℕ) : Finset ℕ :=
  (range (2*2^k+1)).filter fun z => z ∈ A ∧ 2^k ≤ z ∧ 8*z ≤ 15*2^k

def available (A : Set ℕ) (k : ℕ) : Finset ℕ :=
  (range (2*2^k+1)).filter fun z => z ∈ A ∧ 2^k ≤ z ∧ z+k < 2*2^k

def priority (A : Set ℕ) (k : ℕ) : Finset ℕ :=
  (early A k).filter fun z => (early A (k-1)).card ≤ 16*k → 5*2^k ≤ 4*z

def options (A : Set ℕ) (k : ℕ) : Finset ℕ :=
  if 16*(k+1) < (priority A k).card then priority A k else available A k

lemma in_early (hz : z ∈ A) (hl : 2^k ≤ z) (hu : 8*z ≤ 15*2^k) :
    z ∈ early A k := mem_filter.mpr ⟨mem_range.mpr (by omega),hz,hl,hu⟩

lemma many (hg : Growth A M h) (hk : M+10 ≤ k) :
    16*(k+1) < (available A k).card := by
  let n := 2*2^k
  have hr := reserve hg hk (n := n) (by unfold n; omega) (even_two_mul _)
  let S := (available A k).image fun z => n-z
  have sub : rows A n ⊆ range (k+1) ∪ S := by
    intro x hx
    obtain ⟨hh,_,hy,hl⟩ := mem_filter.mp hx
    have hu := mem_range.mp hh
    apply mem_union.mpr
    by_cases h : x < k+1
    · exact .inl (mem_range.mpr h)
    right
    refine mem_image.mpr ⟨n-x,?_,by omega⟩
    refine mem_filter.mpr ⟨mem_range.mpr ?_,hy,?_,?_⟩ <;> unfold n at * <;> omega
  have hb := (card_le_card sub).trans (card_union_le _ _)
  have hs : S.card ≤ (available A k).card := card_image_le
  rw [card_range] at hb
  omega

lemma middle (hg : Growth A M h) (hk : M+10 ≤ k)
    (hs : (early A (k-1)).card ≤ 16*k) : 16*(k+1) < (priority A k).card := by
  let n := 2*(7*2^(k-3))
  have e1 : 2^k = 2*2^(k-1) := by
    conv => lhs; rw [show k = k-1+1 by omega,pow_succ,mul_comm]
  have e3 : 2^k = 8*2^(k-3) := by
    conv => lhs; rw [show k = k-3+3 by omega,pow_add,mul_comm]
    rfl
  have en : 4*n=7*2^k := by unfold n; omega
  have hr := reserve hg hk (n := n) (by omega) (even_two_mul _)
  let S := (priority A k).image fun z => n-z
  have sub : rows A n ⊆ early A (k-1) ∪ S := by
    intro x hx
    obtain ⟨hh,ha,hy,hl⟩ := mem_filter.mp hx
    have hu := mem_range.mp hh
    apply mem_union.mpr
    by_cases h : 2^(k-1) ≤ x
    · exact .inl (in_early ha h (by omega))
    right
    refine mem_image.mpr ⟨n-x,?_,by omega⟩
    exact mem_filter.mpr ⟨in_early hy (by omega) (by omega),by omega⟩
  have hb := (card_le_card sub).trans (card_union_le _ _)
  have hS : S.card ≤ (priority A k).card := card_image_le
  omega

lemma choices (hg : Growth A M h) (hk : M+10 ≤ k) : 16*(k+1) < (options A k).card := by
  unfold options
  split
  · assumption
  exact many hg hk

structure Good (A : Set ℕ) (k z : ℕ) : Prop where
  mem : z ∈ A
  lo : 2^k ≤ z
  hi : z+k < 2^(k+1)
  safe : 8*z ≤ 15*2^k ∨ (early A k).card ≤ 16*(k+1)
  lead : (early A (k-1)).card ≤ 16*k → 5*2^k ≤ 4*z

lemma good (hg : Growth A M h) (hk : M+10 ≤ k) (hz : z ∈ options A k) :
    Good A k z := by
  unfold options at hz
  split at hz
  · obtain ⟨he,hp⟩ := mem_filter.mp hz
    obtain ⟨_,ha,hl,hu⟩ := mem_filter.mp he
    have hh := room (k := k) (by omega)
    exact ⟨ha,hl,by rw [pow_succ]; omega,.inl hu,hp⟩
  rename_i hn
  obtain ⟨_,ha,hl,hu⟩ := mem_filter.mp hz
  have hp : ¬(early A (k-1)).card ≤ 16*k := fun hs => hn (middle hg hk hs)
  have hq : priority A k = early A k := by
    apply filter_true_of_mem
    exact fun _ _ h => (hp h).elim
  rw [hq] at hn
  exact ⟨ha,hl,by rw [pow_succ]; omega,.inr (le_of_not_gt hn),fun h => (hp h).elim⟩

end
end RecurrentBasis.Wide
