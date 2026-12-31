import TrRound
import TrEnergy

namespace ThreeWindows
open Finset
noncomputable section

def overlap (B : Finset ℕ) (a b : ℕ) : ℝ :=
  (((B ×ˢ B).filter (fun uv => uv.1+a = uv.2+b)).card : ℝ)

def cost (B A : Finset ℕ) : ℝ := ∑ a ∈ A, ∑ b ∈ A.erase a, overlap B a b
def mask (B : Finset ℕ) (a x : ℕ) : ℝ := ∑ u ∈ B, if u+a=x then 1 else 0
def load (B s : Finset ℕ) (w : ℕ → ℝ) (x : ℕ) := ∑ a ∈ s, w a * mask B a x

variable {s B : Finset ℕ} {m k : ℕ} {L : ℝ}

theorem overlap_dot {a b : ℕ} (h : ∀ u ∈ B, u+a < m) :
    overlap B a b = ∑ x ∈ range m, mask B a x * mask B b x := by
  unfold overlap mask
  rw [← sum_boole, sum_product, sum_comm]
  simp only [sum_mul,mul_sum]
  rw [sum_comm (s := range m)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm (s := range m)]
  refine sum_congr rfl fun u hu => ?_
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,mem_range,ite_eq_left (h u hu)]
  simp only [eq_comm]

theorem overlap_symm (B : Finset ℕ) (a b : ℕ) : overlap B a b = overlap B b a := by
  unfold overlap
  apply congrArg Nat.cast
  exact card_bij' (fun z _ => z.swap) (fun z _ => z.swap)
    (by rintro ⟨x,y⟩ h; simp only [mem_filter,mem_product,Prod.swap_prod_mk] at *; tauto)
    (by rintro ⟨x,y⟩ h; simp only [mem_filter,mem_product,Prod.swap_prod_mk] at *; tauto)
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem bill_eq (h : ∀ u ∈ B, ∀ a ∈ s, u+a < m) (w : ℕ → ℝ) :
    Swap.bill s (overlap B) w w = energy m (load B s w) := by
  unfold energy load Swap.bill Swap.rate
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm (s := range m)]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm (s := range m)]
  refine sum_congr rfl fun b _ => ?_
  rw [overlap_dot (b := b) (m := m) (fun u hu => h u hu a ha),mul_sum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  ring

theorem take_set (h : ∀ u ∈ B, ∀ a ∈ s, u+a < m)
    (w : ℕ → ℝ) (hl : 0 < L) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ L)
    (ht : ∑ i ∈ s, w i = (k:ℝ)*L) :
    ∃ A ⊆ s, A.card = k ∧ L^2 * cost B A ≤ energy m (load B s w) := by
  let q := fun a b => if a=b then 0 else overlap B a b
  have hs : ∀ a b, q a b = q b a := by
    intro a b
    unfold q
    rw [overlap_symm B a b]
    by_cases e : a = b
    · subst b; rfl
    simp [e,Ne.symm e]
  have hd : ∀ a, q a a = 0 := fun a => ite_eq_left rfl
  have hq : ∀ a b, 0 ≤ q a b := by
    intro a b
    unfold q
    split
    · exact le_rfl
    exact Nat.cast_nonneg _
  obtain ⟨A,ha,hk,hc⟩ := Swap.round hs hd hq hl hw ht
  have he : cost B A = ∑ a ∈ A, ∑ b ∈ A.erase a, q a b := by
    refine sum_congr rfl fun a _ => sum_congr rfl fun b hb => ?_
    exact (ite_eq_right (ne_of_mem_erase hb).symm).symm
  refine ⟨A,ha,hk,?_⟩
  rw [he, ← bill_eq h]
  refine hc.trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hw j hj).1) (hw i hi).1)
  unfold q
  split
  · exact Nat.cast_nonneg _
  exact le_rfl

end
end ThreeWindows

#print axioms ThreeWindows.overlap_dot
#print axioms ThreeWindows.overlap_symm
#print axioms ThreeWindows.bill_eq
#print axioms ThreeWindows.take_set
