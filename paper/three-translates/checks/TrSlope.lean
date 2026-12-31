import TrAverage

/-! A maximizing step and a short averaging length determined by its deficit. -/
namespace ThreeWindows
open Finset
noncomputable section

theorem slope {T : ℕ} (d : ℕ → ℝ) (hd : ∀ v, 0 ≤ d v)
    (bad : ∀ t ≤ T, ∀ u ≤ t, d t / 3 + d (t-u) / 6 + d u / 9 < (T:ℝ) / 2) :
    ∃ t ≤ T, 0 < t ∧ 0 < (t:ℝ) - d t ∧
      ∀ u ≤ t, d u < 15/2*((t:ℝ)-d t) + 15/4*u := by
  have hD : d T < T := by
    have h := bad T le_rfl 0 (Nat.zero_le _)
    rw [Nat.sub_zero] at h
    linarith only [h,hd 0]
  obtain ⟨t,ht,hmax⟩ := exists_max_image (range (T+1)) (fun i => 5*(i:ℝ) - 2*d i)
    ⟨T,mem_range.mpr (by omega)⟩
  have h : t ≤ T := Nat.le_of_lt_succ (mem_range.mp ht)
  have e := hmax T (mem_range.mpr (by omega))
  have hl : (t:ℝ) ≤ T := Nat.cast_le.mpr h
  have hδ : 0 < (t:ℝ) - d t := by linarith only [hD,e,hl]
  refine ⟨t,h,Nat.cast_pos.mp (by linarith only [hδ,hd t] : (0:ℝ)<t),hδ,?_⟩
  intro u hu
  have h₁ := hmax (t-u) (mem_range.mpr (by omega))
  rw [Nat.cast_sub hu] at h₁
  linarith only [hD,e,h₁,bad t h u hu]

theorem short_length {t : ℕ} (ht : 0 < t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : ℕ, 0 < h ∧ h ≤ t ∧ (h:ℝ)-1 < 2*δ ∧ (h=t ∨ 2*δ ≤ h) := by
  let P (h : ℕ) := h=t ∨ 2*δ ≤ h
  have he : ∃ h : ℕ, P h := ⟨t,Or.inl rfl⟩
  let h := Nat.find he
  have hm : h ≤ t := Nat.find_min' he (Or.inl rfl)
  have hp : P h := Nat.find_spec he
  have hn : 0 < h := by
    by_contra! hh
    have hz : h = 0 := by omega
    rw [hz] at hp
    rcases hp with hp|hp
    · omega
    rw [Nat.cast_zero] at hp
    linarith only [hp,hδ]
  refine ⟨h,hn,hm,?_,hp⟩
  have hl : ¬ P (h-1) := Nat.find_min he (show h-1<h by omega)
  have he' : ((h-1:ℕ):ℝ) < 2*δ := lt_of_not_ge (fun hi => hl (Or.inr hi))
  simpa only [Nat.cast_sub hn,Nat.cast_one] using he'

theorem index_sum (h : ℕ) :
    2 * (∑ u ∈ range h, (u:ℝ)) = h * ((h:ℝ)-1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [ih]

theorem sharp_choice {n T : ℕ} {f : ℕ → ℝ} (stop : Stops n f)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hm : 75/4*(T:ℝ) ≤ mass n f) :
    ∃ t ≤ T, ∃ u ≤ t, (T:ℝ) / 2 ≤ loss n f 1 t / 3 + loss n f 1 (t-u) / 6 + loss n f 1 u / 9 := by
  by_contra! bad
  let d := loss n f 1
  obtain ⟨t,ht,hp,hd,hlin⟩ := slope d (loss_nonneg n hb) bad
  obtain ⟨h,hh,hht,hδ,hs⟩ := short_length hp hd
  have hh' : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have hx : d h ≤ 15/2*h := by
    rcases hs with hs|hs
    · subst h
      linarith only [hd,hh']
    linarith only [hlin h hht,hs]
  have hm' : 75/4*(t:ℝ) ≤ mass n f := by
    linarith only [hm,show (t:ℝ) ≤ T from Nat.cast_le.mpr ht]
  have ha : (t:ℝ)*(45/4*h + d h) ≤ h * mass n f := by
    linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg t),
      mul_le_mul_of_nonneg_left hm' hh'.le]
  have hlo := loss_average hp stop hb h (by norm_num : (2:ℝ) ≤ 45/4) ha
  have hup := sum_lt_sum_of_nonempty (show (range h).Nonempty from ⟨0, mem_range.mpr hh⟩)
    (fun u hu => hlin u ((mem_range.mp hu).le.trans hht))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum] at hup
  unfold d at *
  linarith only [hlo,hup,index_sum h,mul_lt_mul_of_pos_left hδ hh']

end
end ThreeWindows

#print axioms ThreeWindows.slope
#print axioms ThreeWindows.short_length
#print axioms ThreeWindows.index_sum
#print axioms ThreeWindows.sharp_choice
