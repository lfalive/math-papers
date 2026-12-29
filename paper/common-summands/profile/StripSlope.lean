import ProfileBuchstab
namespace BuchstabGrid

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem offset : (run 1800).d = ⟨2908252911207774,2908431474750899⟩ := by decide +kernel

theorem previous {v : ℝ → ℝ} (hv : Delay v) :
    2.908252911207774 ≤ v (259/50) ∧ v (259/50) ≤ 2.908431474750899 := by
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
  have he := h₅ 1800 (by decide)
  rw [offset] at he
  norm_num [Contains,sampled,width,scale] at he
  constructor <;> linarith only [he.1,he.2]

theorem first {v : ℝ → ℝ} (hv : Delay v) :
    1.4695 < 2*(v (309/50)-1) - (309/259)*v (259/50) ∧
    2*(v (309/50)-1) - (309/259)*v (259/50) < 1.4702 := by
  have ha := beta hv
  have hb := previous hv
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

#print axioms offset
#print axioms first
end BuchstabGrid
