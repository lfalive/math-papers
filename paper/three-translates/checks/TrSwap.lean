import TrLoss

/-! A two-coordinate exchange for a nonnegative price without loops. -/
namespace ThreeWindows
namespace Swap
open Finset
noncomputable section

def rate (s : Finset ℕ) (q : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ s, w j * q i j

def bill (s : Finset ℕ) (q : ℕ → ℕ → ℝ) (u v : ℕ → ℝ) :=
  ∑ i ∈ s, u i * rate s q v i

def push (w : ℕ → ℝ) (a b : ℕ) (t : ℝ) (i : ℕ) :=
  w i + (if a = i then t else 0) - (if b = i then t else 0)

def active (s : Finset ℕ) (w : ℕ → ℝ) (L : ℝ) :=
  s.filter (fun i => 0 < w i ∧ w i < L)

variable {s : Finset ℕ} {q : ℕ → ℕ → ℝ} {w : ℕ → ℝ} {a b : ℕ} {L : ℝ}

theorem symmetry (hs : ∀ x y, q x y = q y x) (s : Finset ℕ) (u v : ℕ → ℝ) :
    bill s q u v = bill s q v u := by
  simp only [bill, rate, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [hs y x]
  ring

theorem push_sum (ha : a ∈ s) (hb : b ∈ s) (w : ℕ → ℝ) (t : ℝ) :
    ∑ x ∈ s, push w a b t x = ∑ x ∈ s, w x := by
  simp [push,sum_sub_distrib,sum_add_distrib,ha,hb]

theorem push_bill (ha : a ∈ s) (hb : b ∈ s) (q : ℕ → ℕ → ℝ)
    (u v : ℕ → ℝ) (t : ℝ) :
    bill s q (push u a b t) v = bill s q u v + t * (rate s q v a - rate s q v b) := by
  simp [push,bill,sub_mul,add_mul,ite_mul,sum_sub_distrib,sum_add_distrib,ha,hb]
  ring

theorem push_rate (ha : a ∈ s) (hb : b ∈ s) (q : ℕ → ℕ → ℝ)
    (u : ℕ → ℝ) (t : ℝ) (i : ℕ) :
    rate s q (push u a b t) i = rate s q u i + t * (q i a - q i b) := by
  simp [push,rate,sub_mul,add_mul,ite_mul,sum_sub_distrib,sum_add_distrib,ha,hb]
  ring

theorem cheaper (hs : ∀ x y, q x y = q y x)
    (hd : ∀ x, q x x = 0) (hq : ∀ x y, 0 ≤ q x y)
    (ha : a ∈ s) (hb : b ∈ s)
    (hle : rate s q w a ≤ rate s q w b) {t : ℝ} (ht : 0 ≤ t) :
    bill s q (push w a b t) (push w a b t) ≤ bill s q w w := by
  rw [push_bill ha hb, symmetry hs s w, push_bill ha hb, push_rate ha hb, push_rate ha hb,
    hd a,hd b,hs b a]
  linarith only [mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hle),
    mul_nonneg (sq_nonneg t) (hq a b)]

theorem improve (hs : ∀ x y, q x y = q y x) (hd : ∀ x, q x x = 0)
    (hq : ∀ x y, 0 ≤ q x y) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ L)
    (ha : a ∈ active s w L) (hb : b ∈ active s w L) (hne : a ≠ b)
    (hle : rate s q w a ≤ rate s q w b) :
    ∃ v : ℕ → ℝ, (∀ i ∈ s, 0 ≤ v i ∧ v i ≤ L) ∧
      (∑ i ∈ s, v i) = ∑ i ∈ s, w i ∧ bill s q v v ≤ bill s q w w ∧
      (active s v L).card < (active s w L).card := by
  obtain ⟨as',a₀,a₁⟩ := mem_filter.mp ha
  obtain ⟨bs',b₀,b₁⟩ := mem_filter.mp hb
  let t := min (L - w a) (w b)
  let v := push w a b t
  have ht : 0 ≤ t := le_min (sub_nonneg.mpr a₁.le) b₀.le
  have ta : t ≤ L - w a := min_le_left ..
  have tb : t ≤ w b := min_le_right ..
  have va : v a = w a + t := by simp [v,push,hne.symm]
  have vb : v b = w b - t := by simp [v,push,hne]
  have off (i : ℕ) (hi : a ≠ i) (hj : b ≠ i) : v i = w i := by simp [v,push,hi,hj]
  refine ⟨v, ?_, push_sum as' bs' w t, cheaper hs hd hq as' bs' hle ht, ?_⟩
  · intro i hi
    by_cases hai : a = i
    · rw [←hai,va]
      constructor <;> linarith
    by_cases hbi : b = i
    · rw [←hbi,vb]
      constructor <;> linarith
    rw [off i hai hbi]
    exact hw i hi
  apply card_lt_card
  constructor
  · intro i hi
    by_cases hai : a = i
    · exact hai ▸ ha
    by_cases hbi : b = i
    · exact hbi ▸ hb
    simpa only [active,mem_filter,off i hai hbi] using hi
  intro h
  rcases le_total (L-w a) (w b) with hu|hu
  · have hh := (mem_filter.mp (h ha)).2.2
    rw [va,show t=L-w a from min_eq_left hu] at hh
    linarith
  have hh := (mem_filter.mp (h hb)).2.1
  rw [vb,show t=w b from min_eq_right hu] at hh
  linarith

end
end Swap
end ThreeWindows

#print axioms ThreeWindows.Swap.symmetry
#print axioms ThreeWindows.Swap.push_sum
#print axioms ThreeWindows.Swap.push_bill
#print axioms ThreeWindows.Swap.push_rate
#print axioms ThreeWindows.Swap.cheaper
#print axioms ThreeWindows.Swap.improve
