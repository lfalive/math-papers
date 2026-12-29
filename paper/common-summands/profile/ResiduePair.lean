import ResidueGcd

namespace Pencils
open Finset

def congr (a : ℕ → ℕ) (q h : ℕ) := h % q = a q
instance (a : ℕ → ℕ) (q h : ℕ) : Decidable (congr a q h) := by unfold congr; infer_instance

def meet (a : ℕ → ℕ) (H q r : ℕ) := (U H).filter fun h => congr a q h ∧ congr a r h

theorem common (a : ℕ → ℕ) (H q r : ℕ) :
    (meet a H q r).card ≤ H / q.lcm r + 1 := by
  let d := q.lcm r
  have hf : Set.InjOn (fun h => h/d) (meet a H q r) := by
    intro x hx y hy he
    obtain ⟨_,hq,hr⟩ := mem_filter.mp hx
    obtain ⟨_,hq',hr'⟩ := mem_filter.mp hy
    have hm : x%d = y%d := Nat.mod_lcm (Eq.trans hq (Eq.symm hq')) (Eq.trans hr (Eq.symm hr'))
    change x / d = y / d at he
    have hi := Nat.mod_add_div x d
    rw [hm,he,Nat.mod_add_div] at hi
    exact hi.symm
  rw [← card_image_of_injOn hf,← card_range (H / q.lcm r + 1)]
  apply card_le_card
  intro k hk
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem.mp (mem_filter.mp hx).1).2))

theorem charge (a : ℕ → ℕ) (H q r : ℕ) :
    q*r*(meet a H q r).card ≤ H*q.gcd r + q*r := by
  apply le_trans (Nat.mul_le_mul_left _ (common a H q r))
  rw [Nat.mul_add,Nat.mul_one]
  apply Nat.add_le_add_right
  calc
    _ = (H/q.lcm r*q.lcm r) * q.gcd r := by
      rw [← Nat.gcd_mul_lcm q r]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)

#print axioms common
#print axioms charge
end Pencils
