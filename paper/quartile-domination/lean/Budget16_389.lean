import Density389

/-! The priority schedule with prices from nonincreasing step weights. -/
open Finset
namespace WoW389.Pri
noncomputable section

def base (m : ℕ) (Q : ℕ → ℕ → ℝ) (h : ℕ) :=
  (∑ j ∈ range (m-1), unitBase (Q h j) h m j) / m

def charge (m T : ℕ) (Q : ℕ → ℕ → ℝ) (a s l : ℕ) :=
  (∑ j ∈ range (m-1), Q a j * toll s l m T j) / ((m:ℝ)*T)

def bill (m T : ℕ) (Q : ℕ → ℕ → ℝ) (I D : ℝ) : Tariff :=
  fun a s l => if 0 < s ∨ 2 ≤ l then charge m T Q a s l else max 0 (target I D a)

variable {Q : ℕ → ℕ → ℝ} {m T : ℕ} {I D : ℝ}

theorem bill_nn (hQ : ∀ i j, 0 ≤ Q i j) (a s l : ℕ) : 0 ≤ bill m T Q I D a s l := by
  unfold bill
  split
  · exact div_nonneg (sum_nonneg fun j hj =>
      mul_nonneg (hQ a j) (toll_nn _ _ _ (by have := mem_range.mp hj; omega))) (by positivity)
  · exact le_max_left _ _

theorem blocks {V : Type} (F : Finset V) (a s l : V → ℕ) {h : ℕ}
    (hp : 1 ≤ h) (hc : h ≤ 3) (hs : ∀ v ∈ F, 0 < s v ∨ 2 ≤ l v)
    (hm : 0 < m) (hT : 0 < T)
    (hQ : ∀ i j, 0 ≤ Q i j) (ha : ∀ v ∈ F, ∀ j < m-1, Q h j ≤ Q (a v) j) :
    base m Q h - ∑ v ∈ F, charge m T Q (a v) (s v) (l v) ≤
      ∑ t : Fin (m*T), step (m*T) h t.val * ∏ v ∈ F, gain (s v) (l v) (top t) := by
  change _ ≤ ∑ t : Fin (m*T), unitGain F s l h (m*T) t.val
  rw [Fin.sum_univ_eq_sum_range (unitGain F s l h (m*T)),sum_times]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le m 1)) ?_)
  · have hh := sum_le_sum (s := range (m-1)) fun j hj =>
      block F s l Q a (hQ h j) hp hc (show j+1 < m by have := mem_range.mp hj; omega)
        hT hs fun v hv => ha v hv j (mem_range.mp hj)
    rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_comm (s := range (m-1)) (t := F)] at hh
    have hn : 0 < (m:ℝ)*T := by positivity
    rw [← div_le_iff₀' hn] at hh
    unfold base charge
    simp only [div_eq_mul_inv,← sum_mul]
    refine le_trans (le_of_eq ?_) hh
    field_simp
  · intro j hj _
    apply sum_nonneg
    intro i hi
    apply unit_nn
    have hu := Nat.mul_le_mul_right T (mem_range.mp hj)
    rw [Nat.succ_mul] at hu
    have := mem_range.mp hi
    omega

theorem guaranteed (hm : 0 < m) (hT : 0 < T) (hd : 0 ≤ D)
    (hQ : ∀ i j, 0 ≤ Q i j)
    (hmono : ∀ a h, 1 ≤ a → a ≤ h → h ≤ 3 → ∀ j < m-1, Q h j ≤ Q a j)
    (hb : ∀ h, 1 ≤ h → h ≤ 3 → target I D h ≤ base m Q h) :
    Guarantee (m*T) I D (bill m T Q I D) := by
  refine ⟨bill_nn hQ,?_⟩
  intro V F a s l h hp hc ha
  by_cases hs : ∀ v ∈ F, 0 < s v ∨ 2 ≤ l v
  · have e : ∀ v ∈ F, bill m T Q I D (a v) (s v) (l v) = charge m T Q (a v) (s v) (l v) :=
      fun v hv => ite_eq_left (hs v hv)
    rw [sum_congr rfl e]
    exact (sub_le_sub (hb h hp hc) le_rfl).trans
      (blocks F a s l hp hc hs hm hT hQ
        (fun v hv => hmono _ _ (ha v hv).1 (ha v hv).2 hc))
  · push Not at hs
    obtain ⟨v,hv,hv₁,hv₂⟩ := hs
    refine le_trans (sub_nonpos.mpr ?_) (sum_nonneg fun t _ => unit_nn F s l h _ t.val t.isLt)
    refine le_trans ?_ (single_le_sum (f := fun u => bill m T Q I D (a u) (s u) (l u))
      (fun _ _ => bill_nn hQ _ _ _) hv)
    rw [bill,ite_eq_right (by omega)]
    exact le_max_of_le_right (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_right (ha v hv).2 1) hd) _)

#print axioms guaranteed
end
end WoW389.Pri
