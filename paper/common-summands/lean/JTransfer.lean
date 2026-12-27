import JBatch

open Finset Real Filter
open scoped Classical
noncomputable section
namespace ShiftBatch

def Late (P : ℕ → Prop) : Prop := ∃ N : ℕ, 4 ≤ N ∧ ∀ n ≥ N, Even n → P n
def Miss (n : ℕ) := ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q
def bad (n : ℕ) := (Ico 2 n).filter fun x =>
  (∀ p : ℕ, p ∈ x.primeFactors → (n:ℝ)^(50/309:ℝ) ≤ (p:ℝ)) ∧ ¬ x.Prime ∧ (n-x).Prime
def density (n : ℕ) := ((bad n).card:ℝ)/Y n
def price (n : ℕ) (A : Finset ℕ) := ∑ a ∈ A, ∑ c ∈ A.erase a,
  ((((bad n) ×ˢ (bad n)).filter fun uv => uv.1+a = uv.2+c).card:ℝ)
def Cheap (n : ℕ) := ∃ A : Finset ℕ,
  ((∀ a ∈ A, 100*a ≤ n) ∧ 10*(n:ℝ) ≤ (A.card:ℝ)*Y n) ∧
    (n:ℝ)*price n A ≤ 6352452/1000000*((A.card:ℝ)*Y n)^2
def good (n : ℕ) := Cheap n ∧ 999/3000*Y n ≤ ((C n).card:ℝ)
def shifts (n q a : ℕ) := (Icc 1 (H n)).filter fun h => h % q = a ∧ good (n+2*h)

/- Three input statements are checked against their published declarations by verify.py. -/
def WindowInput := Late fun n => ∀ q : ℕ, 0 < q → (q:ℝ)^30 ≤ n →
  ∀ a < q, H n ≤ 2*q*(shifts n q a).card
def CapInput := Late fun n => Cheap n → density n < 259/100
def MissInput := ∀ ε : ℝ, 0 < ε → Late fun n =>
  Miss n → 0 < Y n ∧ 3266958/1000000 - ε ≤ density n

def Size (n q k : ℕ) : Prop := 1 ≤ k ∧
  ((k:ℝ) ≤ (n:ℝ)^(1/4:ℝ) ∨ 128*q*(k:ℝ)*log n ≤ twins*H n)

def Pattern (n q a k : ℕ) : Prop :=
  ∃ T : Finset ℕ, T.card = k ∧
    (∀ i ∈ T, i ∈ Icc 1 (H n) ∧ i % q = a ∧ good (n+2*i)) ∧
    ∃ V ⊆ n.primesLE, V.Nonempty ∧ δ n ^ (k-1)*M n ≤ (V.card:ℝ) ∧ Shared n T V

lemma expand {n q a k : ℕ} (h : Batch n k (shifts n q a)) : Pattern n q a k := by
  obtain ⟨T,hT,hc,h⟩ := h
  exact ⟨T,hc,fun i hi => mem_filter.mp (hT hi),h⟩

theorem patterns (hw : WindowInput) : Late fun n =>
    ∀ q : ℕ, 0 < q → (q:ℝ)^30 ≤ n → ∀ a < q, ∀ k : ℕ, Size n q k → Pattern n q a k := by
  obtain ⟨N,hN,hw⟩ := hw
  obtain ⟨L,hL⟩ := eventually_atTop.mp ((many.and short).and quota)
  refine ⟨max N L,by omega,?_⟩
  intro n hn he q hq hq' a ha k hk
  obtain ⟨⟨hm,hs⟩,hu⟩ := hL n (by omega)
  let J := shifts n q a
  have hJ : H n ≤ 2*q*J.card := hw n (by omega) he q hq hq' a ha
  have hRich (i) (hi : i ∈ J) : 1 ≤ i ∧ 8*i ≤ n ∧ Rich n i := by
    obtain ⟨h,_,_,hr⟩ := mem_filter.mp hi
    obtain ⟨hl,hb⟩ := mem_Icc.mp h
    exact ⟨hl,by have := hs.2;omega,hr⟩
  apply expand
  apply hm J hRich k hk.1
  rcases hk.2 with h|h
  · exact h.trans (hu q J.card hq' hJ)
  have hp := log_pos (show 1 < (n:ℝ) by exact_mod_cast (show 1 < n by omega))
  have hx : (H n:ℝ) ≤ 2*q*(J.card:ℝ) := by exact_mod_cast hJ
  have hq0 : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  unfold δ
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hq0
  linarith only [h,mul_le_mul_of_nonneg_left hx twins_pos.le]

theorem drop (hm : MissInput) (hc : CapInput) : Late fun n =>
    Miss n → ∀ i : ℕ, Cheap (n+2*i) → density (n+2*i)+67/100 < density n := by
  obtain ⟨N,hN,hs⟩ := hm (1/1000) (by norm_num)
  obtain ⟨L,_,hl⟩ := hc
  refine ⟨max N L,by omega,?_⟩
  intro n hn he h i hi
  have hb := (hs n (by omega) he h).2
  have ht := hl (n+2*i) (by omega) (he.add (even_two_mul _)) hi
  linarith only [ht,hb]

end ShiftBatch
