import ProfileBuchstab

open MeasureTheory
namespace BuchstabGrid

theorem central {v : ℝ → ℝ} (hv : Delay v) :
    0.9356 < v 5/3 ∧ v 6/3 < 1.123 := by
  have hh := enclose hv
  have h₁ : Row (sampled v) 1 (fun _ => unit) := by
    intro i hi
    rw [one_mul]
    exact hh.init i hi
  have h₂ : Row (sampled v) 2 Cell.a :=
    scan hh 1 (by decide) (by decide) _ _ h₁ rfl (by intro i; rw [run];simp [nextCell])
  have h₃ := scan hh 2 (by decide) (by decide) _ Cell.b h₂ joins.1 (by intro i;rw [run];rfl)
  have h₄ := scan hh 3 (by decide) (by decide) _ Cell.c h₃ joins.2.1 (by intro i;rw [run];rfl)
  have h₅ := scan hh 4 (by decide) (by decide) _ Cell.d h₄ joins.2.2.1 (by intro i;rw [run];rfl)
  have ha := (h₅ 0 (by decide)).1
  have hb := (all hh 0 (by decide)).2
  norm_num [sampled,width,scale,run,start] at ha hb
  constructor <;> linarith only [ha,hb]

structure Dickman (r : ℝ → ℝ) : Prop where
  on_unit : ∀ u, 0 ≤ u → u ≤ 1 → r u = 1
  down : ∀ a b, 0 ≤ a → a ≤ b → r b ≤ r a
  int : ∀ a, 1 ≤ a → IntervalIntegrable r volume (a-1) a
  delay : ∀ a, 1 ≤ a → a*r a = ∫ t in a-1..a, r t

theorem decay {r : ℝ → ℝ} (h : Dickman r) {a : ℝ} (ha : 1 ≤ a) :
    a*r a ≤ r (a-1) := by
  have ht : (∫ t in a-1..a, r t) ≤ ∫ _ : ℝ in a-1..a, r (a-1) := by
    refine intervalIntegral.integral_mono_on (by linarith) (h.int a ha) intervalIntegrable_const ?_
    exact fun t h' => h.down _ _ (by linarith) h'.1
  rw [intervalIntegral.integral_const,smul_eq_mul] at ht
  rw [h.delay _ ha]
  linarith only [ht]

theorem small {r : ℝ → ℝ} (h : Dickman r) {u : ℝ} (hu : 4.999 ≤ u) : r u ≤ 0.0085 := by
  have h₀ := h.down 0 (4.999-1-1-1-1) le_rfl (by norm_num)
  rw [h.on_unit 0 le_rfl (by norm_num)] at h₀
  have ha := decay h (show 1 ≤ (4.999:ℝ) by norm_num)
  have hb := decay h (show 1 ≤ (4.999:ℝ)-1 by norm_num)
  have hc := decay h (show 1 ≤ (4.999:ℝ)-1-1 by norm_num)
  have hd := decay h (show 1 ≤ (4.999:ℝ)-1-1-1 by norm_num)
  apply (h.down _ _ (by norm_num) hu).trans
  linarith only [h₀,ha,hb,hc,hd]

#print axioms central
#print axioms small
end BuchstabGrid
