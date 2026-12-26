import Legal389

/-! A successful finite multiplication certifies the price for all finite
graphs of minimum degree three and n ≤ 60m. -/
open Finset
namespace WoW389.Grid
noncomputable section

theorem scan_sound (t A b : ℕ) (W : List Ticket) (k : ℕ) (h : 0 < scan t A b W k) :
    (∀ d ∈ Ico 3 (k+3), Permitted t d A (slot t W d)) ∧
    scan t A b W k = ∏ d ∈ Ico 3 (k+3), charge t d b (slot t W d) := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan] at h
    split at h
    next he =>
      obtain ⟨hp,hv⟩ := ih (Nat.pos_of_mul_pos_right h)
      constructor
      · intro d hd
        obtain ⟨h1,h2⟩ := mem_Ico.mp hd
        by_cases e : d = k+3
        · subst d; exact he
        · exact hp d (mem_Ico.mpr ⟨h1,by omega⟩)
      · rw [scan,ite_eq_left he,hv,show k+1+3 = k+3+1 by omega,
          prod_Ico_succ_top (by omega : 3 ≤ k+3)]
    next => omega

set_option maxRecDepth 4096 in
theorem verify_price {t A b : ℕ} {W : List Ticket} (ht : t ≤ 630)
    (h : Verify t A b W) : Price t (frac A) := by
  obtain ⟨hA,hb,hb',hend,hprod⟩ := h
  have hu : t ≤ 700 := by omega
  have hstart := lt_of_lt_of_le (pow_pos hA _) hprod
  obtain ⟨hall,heq⟩ := scan_sound t A b W 60 hstart
  change ∀ d ∈ Ico 3 63, Permitted t d A (slot t W d) at hall
  change scan t A b W 60 = ∏ d ∈ Ico 3 63, charge t d b (slot t W d) at heq
  let L : ℕ → Lens := fun d => if d < 63 then decode (slot t W d) else plain t d
  let C := fun d => frac (charge t d b (slot t W d))
  have htail := cutoff_sound hu hend
  have htail' := lt_of_lt_of_le (frac_pos hb) htail
  refine ⟨frac_pos hA,L,frac b,C,?_,frac_pos hb,?_,?_,?_,?_⟩
  · intro d hd
    unfold L
    split
    next hlo => exact permitted_sound hu hd (hall d (mem_Ico.mpr ⟨hd,hlo⟩))
    next hhi => exact raw_legal ht (le_of_not_gt hhi) htail'
  · rw [frac,div_le_one scale_pos]
    exact_mod_cast hb'
  · intro d hd
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hd
    refine ⟨frac_nn _,frac_mono (min_le_left _ _),?_⟩
    unfold value L
    rw [ite_eq_left hhi]
    exact charge_sound hu hlo b _
  · intro d hd
    unfold value L
    rw [ite_eq_right (not_lt.mpr hd)]
    exact htail.trans (raw_tail ht hd)
  · unfold C frac
    rw [div_pow,prod_div_distrib,prod_const,Nat.card_Ico]
    apply div_le_div_of_nonneg_right _ (pow_nonneg scale_pos.le _)
    rw [heq] at hprod
    exact_mod_cast hprod

#print axioms verify_price
end
end WoW389.Grid
