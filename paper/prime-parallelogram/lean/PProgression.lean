import PBounds
import Mathlib.NumberTheory.LSeries.WeakPNT

/-! The only asymptotic input is the prime number theorem for a single fixed progression. -/
namespace PrimeLaw.Sift
open Finset Filter
open scoped Topology

lemma even_totient {m : ℕ} (hm : 0 < m) (he : 2 ∣ m) : 2*m.totient ≤ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨a,rfl⟩ := he
    rcases Nat.even_or_odd a with ha|ha
    · rw [Nat.totient_two_mul_of_even ha]
      exact Nat.mul_le_mul_left 2 (ih a (by omega) (by omega) ha.two_dvd)
    · rw [Nat.totient_two_mul_of_odd ha]
      exact Nat.mul_le_mul_left 2 (Nat.totient_le _)

lemma pool_pnt {m a : ℕ} (hm : 0 < m) (ha : a.Coprime m) :
    Tendsto (fun x : ℕ => ((pool x m a).card:ℝ)*Real.log x/x) atTop
      (𝓝 ((m.totient:ℝ)⁻¹)) := by
  have : NeZero m := ⟨hm.ne'⟩
  have h := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine h.congr ?_
  intro n
  simp only [Function.comp_apply, Nat.floor_natCast]
  have hfin : (Ioc 0 n).filter (fun p => p.Prime ∧ p ≡ a [MOD m]) = pool n m a := by
    ext i
    simp only [mem_pool,mem_filter,mem_Ioc]
    exact ⟨fun ⟨⟨_,hi⟩,hp,hc⟩ => ⟨⟨hi,hc⟩,hp⟩,
      fun ⟨⟨hi,hc⟩,hp⟩ => ⟨⟨hp.pos,hi⟩,hp,hc⟩⟩
  rw [hfin]

lemma eventual_mass {m a : ℕ} (hm : 0 < m) (he : 2 ∣ m) (ha : a.Coprime m) :
    ∀ᶠ x : ℕ in atTop,
      ((96:ℝ)/64+9/64)*x/m/Real.log x < ((pool x m a).card:ℝ) := by
  have ht : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hs : (2:ℝ)*m.totient ≤ m := by exact_mod_cast even_totient hm he
  have hl : ((96:ℝ)/64+9/64)/m < (m.totient:ℝ)⁻¹ := by
    rw [← one_div,div_lt_div_iff₀ (by positivity) ht]
    linarith
  filter_upwards [(pool_pnt hm ha).eventually (lt_mem_nhds hl),eventually_gt_atTop 1]
    with x hx h₁
  have hxp : (1:ℝ) < x := by exact_mod_cast h₁
  have hxl := Real.log_pos hxp
  have h0 : (0:ℝ) < x := by linarith
  change ((96:ℝ)/64+9/64)/m < ((pool x m a).card:ℝ)*Real.log x/x at hx
  rw [lt_div_iff₀ h0,div_mul_eq_mul_div] at hx
  exact (div_lt_iff₀ hxl).mpr hx

theorem progression {l m a : ℕ} (hl : l.Prime) (hm : 0 < m) (he : 2 ∣ m)
    (hs : Covers m (2*l)) (ha : a.Coprime m) (t T : ℕ) :
    ∃ x p : ℕ, p.Prime ∧ T < p ∧ p ≤ x ∧ p ≡ a [MOD m] ∧ Avoid x m p t := by
  obtain ⟨x,hx,hh,he'⟩ := ((eventual_mass hm he ha).and
    ((eventually_gt_atTop 1).and (eventually_ge_atTop ((64*m+T+1)^8)))).exists
  obtain ⟨z,hz,hz'⟩ := eighthRoot x
  have ht : 64*m+T+1 ≤ z := by
    by_contra! h
    have := Nat.pow_le_pow_left (show z+1 ≤ 64*m+T+1 by omega) 8
    omega
  have hf : (range (T+1)).card ≤ z^6 := by
    rw [card_range]
    exact le_trans (by omega : T+1 ≤ z) (Nat.le_self_pow (by decide : 6 ≠ 0) z)
  obtain ⟨p,hp,hne,hav⟩ := large_avoid hm hh (by omega) hz hz' (by norm_num : (0:ℝ) ≤ 96)
    (control_even hh (by omega) hz' hl hm he hs) t _ hf hx
  obtain ⟨⟨hpx,hpa⟩,hpr⟩ := mem_pool.mp hp
  rw [mem_range] at hne
  exact ⟨x,p,hpr,by omega,hpx,hpa,hav⟩

end PrimeLaw.Sift
