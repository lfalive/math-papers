import StripEndpoints

namespace BuchstabGrid
theorem bounds56 {v : ℝ → ℝ} (hv : Delay v) :
    v 5 < 2.81 ∧ 3.36 < v 6 := by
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
  have ha := (h₅ 0 (by decide)).2
  have hb := (all hh 0 (by decide)).1
  norm_num [sampled,width,scale,run,start] at ha hb
  constructor <;> linarith only [ha,hb]

theorem high {r : ℝ → ℝ} (h : Dickman r) : r 4 ≤ 1/24 ∧ r 5 ≤ 1/120 ∧ r (259/50) ≤ 1/120 := by
  have h₁ := h.on_unit 1 (by norm_num) le_rfl
  have ha := decay h (show 1 ≤ (2:ℝ) by norm_num)
  have hb := decay h (show 1 ≤ (3:ℝ) by norm_num)
  have hc := decay h (show 1 ≤ (4:ℝ) by norm_num)
  have hd := decay h (show 1 ≤ (5:ℝ) by norm_num)
  have he := h.down 5 (259/50) (by norm_num) (by norm_num)
  norm_num at ha hb hc hd
  refine ⟨?_,?_,?_⟩ <;> linarith only [h₁,ha,hb,hc,hd,he]

#print axioms bounds56
#print axioms high
end BuchstabGrid
