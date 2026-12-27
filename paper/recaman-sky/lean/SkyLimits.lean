import SkyTransfer
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

namespace RecamanSky
open Filter Topology

theorem small_limit {f g : ℕ → ℝ} (hg : ∀ n : ℕ, (n:ℝ) ≤ g n)
    (H : ∀ b : ℕ, ∃ C : ℕ, ∀ n : ℕ, 0 ≤ f n ∧ (b:ℝ)*f n ≤ 2*g n + C) :
    Tendsto (fun n => f n/g n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨b,hb⟩ := exists_nat_gt (3/ε)
  have hb' : (0:ℝ) < b := lt_trans (by positivity) hb
  rw [div_lt_iff₀ hε] at hb
  obtain ⟨C,hc⟩ := H b
  refine ⟨C+1, fun n hn => ?_⟩
  have hl : (C:ℝ) < n := by exact_mod_cast hn
  have hn' : 0 < g n := lt_of_le_of_lt (Nat.cast_nonneg _) (hl.trans_le (hg n))
  obtain ⟨hf,hbnd⟩ := hc n
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hf hn'.le),div_lt_iff₀ hn']
  apply lt_of_mul_lt_mul_left _ hb'.le
  linarith only [hbnd,hl,hg n,mul_lt_mul_of_pos_right hb hn']

theorem zero_game (hn : NoCycle) :
    Tendsto (fun n : ℕ => (R n : ℝ) / n) atTop (𝓝 0) := by
  refine small_limit (g := fun n => n) (f := fun n => R n) (fun _ => le_rfl) ?_
  intro b
  obtain ⟨C,hc⟩ := no_cycle_small hn b
  refine ⟨C,fun n => ⟨by positivity,?_⟩⟩
  have h : b*R n ≤ 2*n+C := by have := hc n; omega
  exact_mod_cast h

theorem positive_game (hp : PositiveRate) :
    ∃ p h C, Cycle p h ∧ (∀ n ≥ C, R (n+p) = R n+h) ∧
      Tendsto (fun n : ℕ => (R n : ℝ) / n) atTop (𝓝 ((h:ℝ)/p)) := by
  obtain ⟨p,h,C,ho,hc,hb⟩ := positive_bounds hp
  refine ⟨p,h,C,ho,hc,?_⟩
  have hpos : (0:ℝ) < p := by obtain ⟨_,O⟩ := ho; exact_mod_cast O.period
  have hu : Tendsto (fun n : ℕ => (h:ℝ)/p + ((C:ℝ)+p) * (1/(n:ℝ))) atTop
      (𝓝 ((h:ℝ)/p)) := by
    simpa using (tendsto_const_nhds (x := (h:ℝ)/p)).add
      (tendsto_const_nhds (x := (C:ℝ)+p) |>.mul tendsto_one_div_atTop_nhds_zero_nat)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hl : (n:ℝ)*h ≤ p*(R n:ℝ) := by exact_mod_cast (hb n).1
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hr : (p:ℝ)*R n ≤ n*(h:ℝ)+p*((C:ℝ)+p) := by exact_mod_cast (hb n).2
    field_simp
    linarith

theorem game_dichotomy :
    (NoCycle ∧ Tendsto (fun n : ℕ => (R n : ℝ) / n) atTop (𝓝 0)) ∨
    (∃ p h C, Cycle p h ∧ (∀ n ≥ C, R (n+p) = R n+h) ∧
      Tendsto (fun n : ℕ => (R n : ℝ) / n) atTop (𝓝 ((h:ℝ)/p))) := by
  by_cases hn : NoCycle
  · exact Or.inl ⟨hn,zero_game hn⟩
  · exact Or.inr (positive_game (positive_iff_periodic.mpr (not_not.mp hn)))

variable {a : ℕ → ℕ}

theorem Rec.growth_of_no_cycle (P : Rec a) (ha : NoCycle) :
    Tendsto (fun n : ℕ => (a n:ℝ)/(n:ℝ)^2) atTop (𝓝 0) := by
  refine small_limit (g := fun n => (n:ℝ)^2) (f := fun n => a n) ?_ ?_
  · intro n
    have : n ≤ n^2 := by nlinarith [Nat.zero_le n, Nat.le_mul_self n]
    exact_mod_cast this
  intro b
  obtain ⟨C,hc⟩ := P.small ha b
  refine ⟨C,fun n => ⟨by positivity,?_⟩⟩
  have h : b*a n ≤ 2*n^2+C := by have := (hc n).1; omega
  exact_mod_cast h

theorem Rec.down_of_no_cycle (P : Rec a) (ha : NoCycle) :
    Tendsto (fun n : ℕ => (downs a n:ℝ)/n) atTop (𝓝 (1/2)) := by
  have hz : Tendsto (fun n : ℕ => (bal a n:ℝ)/n) atTop (𝓝 0) := by
    refine small_limit (g := fun n => n) (f := fun n => bal a n) (fun _ => le_rfl) ?_
    intro b
    obtain ⟨C,hc⟩ := P.small ha b
    exact ⟨C,fun n => by exact_mod_cast (hc n).2⟩
  have hlim : Tendsto (fun n : ℕ => (1-(bal a n:ℝ)/n)/2) atTop (𝓝 (1/2)) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub hz).div_const 2
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold bal
  push_cast
  field_simp
  ring

#print axioms game_dichotomy
#print axioms positive_game
#print axioms Rec.growth_of_no_cycle
#print axioms Rec.down_of_no_cycle

end RecamanSky
