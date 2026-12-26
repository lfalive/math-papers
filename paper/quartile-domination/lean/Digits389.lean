import DP389

/-! Base-16 occupancy codes for at most eleven vertices. -/
open Finset
namespace WoW389.Lottery.DP
noncomputable section
variable {V : Type}

def emit (A : Finset V) (t : V → ℕ) := ∑ x ∈ A, token (t x)

theorem occupancy (A : Finset V) (t : V → ℕ) (ha : A.card ≤ 11) (j : ℕ) :
    digit (emit A t) j = (A.filter fun x => t x = j).card := by
  let lo := fun x => if t x < j then token (t x) else 0
  let hi := fun x => if j < t x then token (t x-(j+1)) else 0
  let B := A.filter fun x => t x = j
  have h : ∀ x, token (t x) =
      lo x + token j * ((if t x = j then 1 else 0) + 16 * hi x) := by
    intro x
    unfold lo hi token
    rcases lt_trichotomy (t x) j with he|he|he
    · simp [he,he.ne,not_lt_of_ge he.le]
    · simp [he]
    · rw [ite_eq_right (not_lt_of_ge he.le),ite_eq_left he,ite_eq_right he.ne']
      rw [zero_add,zero_add,← mul_assoc,← pow_succ,← pow_add,Nat.add_sub_of_le he]
  have hl : ∑ x ∈ A, lo x < token j := by
    cases j with
    | zero => simp [lo,token]
    | succ j =>
      have hu : ∀ x ∈ A, lo x ≤ token j := by
        intro x _
        unfold lo
        split
        next e => exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ e)
        next => exact Nat.zero_le _
      have hz := sum_le_sum hu
      rw [sum_const,nsmul_eq_mul,Nat.cast_id] at hz
      apply lt_of_le_of_lt hz
      unfold token
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have he : emit A t = (∑ x ∈ A, lo x) + token j * (B.card + 16 * ∑ x ∈ A, hi x) := by
    rw [emit,sum_congr rfl (fun x _ => h x),sum_add_distrib,← mul_sum,sum_add_distrib,
      ← mul_sum,← card_filter]
  have hb : B.card < 16 := lt_of_le_of_lt (card_filter_le _ _) (by omega)
  unfold digit
  unfold token at hl he
  rw [he,Nat.add_mul_div_left _ _ (by positivity : 0 < (16:ℕ)^j),
    Nat.div_eq_of_lt hl,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]

theorem emit_pos (A : Finset V) (t : V → ℕ) (h : A.Nonempty) : 0 < emit A t := by
  obtain ⟨x,hx⟩ := h
  exact lt_of_lt_of_le (show 0 < token (t x) by unfold token; positivity)
    (single_le_sum (f := fun u => token (t u)) (fun _ _ => Nat.zero_le _) hx)

theorem first_min {A : Finset V} {t : V → ℕ} {x : V} (ha : A.card ≤ 11)
    (hx : x ∈ A) (hm : ∀ v ∈ A, t x ≤ t v) (hh : t x ≤ 5) : first (emit A t) = t x := by
  have hp : digit (emit A t) (t x) ≠ 0 := by
    rw [occupancy A t ha]
    apply Nat.ne_of_gt
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have hz : ∀ i, i < t x → digit (emit A t) i = 0 := by
    intro i hi
    rw [occupancy A t ha]
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun v hv => (hi.trans_le (hm v hv)).ne')
  unfold first
  split_ifs <;> grind

theorem erase_code [DecidableEq V] {A : Finset V} (t : V → ℕ) {x : V} (hx : x ∈ A) :
    emit (A.erase x) t = emit A t - token (t x) := by
  have he : emit (A.erase x) t + token (t x) = emit A t := sum_erase_add _ _ hx
  omega

#print axioms occupancy
end
end WoW389.Lottery.DP
