import Policy389
import Book389

/-! The integer bounds control the two expectations on every actual graph. -/
open Finset
namespace WoW389.Lottery.DP
noncomputable section
variable {V : Type} [DecidableEq V] {H : Net V} {A : Finset V} {b : V → ℕ}

theorem law_upper {a n : ℕ} {M : Lin V} {m : ℝ} {w : Rates}
    (hw : valid w) (hs : simple H) (hf : fit H A b) (ha : A.card ≤ 11)
    (hl : law H A b m M) (hm : 0 ≤ m) (h : 0 < w a n (emit A (code H A b))) :
    M (fun X => pay a n (hits A X)) ≤ m * shift (w a n (emit A (code H A b))) := by
  induction A using Finset.strongInductionOn generalizing n b m M with
  | _ A ih =>
    have hc := hw _ _ _ h
    rcases A.eq_empty_or_nonempty with h0|hp
    · subst A
      have he : emit ∅ (code H ∅ b) = 0 := by simp [emit]
      rw [he] at hc ⊢
      simp only [hits,empty_inter,card_empty,const,hl.total]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (base_ok hc) hm
    obtain ⟨x,hx,hmin⟩ := exists_min_image _ (code H A b) hp
    have hu := hf x hx
    have hb : b x ≤ 2 := by omega
    obtain ⟨h1,h2,h3⟩ := next_ok hb (choose_next hs hf ha hx hmin hc)
    obtain ⟨ht,hu⟩ := fit_remove hf hx
    have ha' := (card_le_card (erase_subset x A)).trans ha
    have ha1 := ih _ (erase_ssubset hx) ht ha' (hl.sub (erase_subset _ _)) hm h1
    have ha2 := ih _ (erase_ssubset hx) hu ha' (hl.conditional hs hx)
      (mul_nonneg hm (mul_nonneg p_ok.1.le (pow_nonneg rho_ok.1 _))) h2
    have e : M (fun X => pay a n (hits A X)) =
        M (fun X => pay a n (hits (A.erase x) X)) + given M x
          (fun X => pay a (n+1) (hits (A.erase x) X)) := by
      conv_lhs => rw [← insert_erase hx]
      rw [hits_expand _ (notMem_erase _ _)]
      simp_rw [pay_step]
      rfl
    rw [e]
    refine (add_le_add ha1 ha2).trans ?_
    rw [mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left h3 hm

theorem fit_basic (ha : chain H) (A : Finset V) : fit H A (fun _ => 0) := by
  intro u _
  have h := ha.2 u
  rw [← card_nbr ha.1] at h
  exact (card_le_card inter_subset_left).trans h

theorem fit_given (ha : chain H) {v : V} (hv : v ∉ A) : fit H A (spike (nbr H v)) := by
  have hh := (fit_remove (fit_basic ha (insert v A)) (mem_insert_self _ _)).2
  simpa [addAt,erase_insert hv,fit] using hh

#print axioms law_upper
end
end WoW389.Lottery.DP
