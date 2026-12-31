import TrOverlap

/-! Intervals of shifts and their representation functions. -/
namespace ThreeWindows
open Finset
noncomputable section

def box (W : ℕ) (x : ℕ) : ℝ := if x < W then 1 else 0
def profile (B : Finset ℕ) (W x : ℕ) : ℝ :=
  ((B.filter (fun b => x+1-W ≤ b ∧ b < x+1)).card : ℝ)

variable {B : Finset ℕ} {N W T i : ℕ}

theorem box_sum (hi : i ≤ T) (W : ℕ) :
    ∑ x ∈ range (W+T), moved (box W) i x = (W:ℝ) := by
  have eq : ∀ x : ℕ, moved (box W) i x = if x ∈ Ico i (i+W) then 1 else (0:ℝ) := by
    intro x
    simp only [moved,box,mem_Ico]
    split_ifs <;> first | rfl | omega
  have h : (range (W+T)).filter (· ∈ Ico i (i+W)) = Ico i (i+W) := by
    ext x
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  simp_rw [eq]
  rw [←sum_filter,h]
  simp

theorem blend_weight (hi : i ≤ T) (W p : ℕ) :
    ∑ x ∈ range (W+T), blend (box W) p T i x = (W:ℝ) * (2*p+1) := by
  have h0 : ∑ x ∈ range (W+T), box W x = (W:ℝ) := by
    simpa only [moved,Nat.zero_le,ite_true,Nat.sub_zero] using box_sum (Nat.zero_le T) W
  simp only [blend,sum_add_distrib,←mul_sum,h0,box_sum hi,box_sum (le_refl T)]
  ring

theorem blend_range (W p T i x : ℕ) : 0 ≤ blend (box W) p T i x ∧
    blend (box W) p T i x ≤ 2*p+1 := by
  have hp : 0 ≤ (p:ℝ) := Nat.cast_nonneg _
  simp only [blend,moved,box]
  split_ifs <;> constructor <;> linarith only [hp]

theorem load_moved (B : Finset ℕ) (W : ℕ) (hi : i ≤ T) (x : ℕ) :
    load B (range (W+T)) (moved (box W) i) x = moved (profile B W) i x := by
  unfold load mask
  simp only [mul_sum]
  rw [sum_comm]
  have step (u : ℕ) :
      (∑ a ∈ range (W+T), moved (box W) i a * (if u+a=x then 1 else 0)) =
      if i ≤ x then (if x-i+1-W ≤ u ∧ u < x-i+1 then (1:ℝ) else 0) else 0 := by
    by_cases h : i ≤ x ∧ x-i+1-W ≤ u ∧ u < x-i+1
    · rw [ite_eq_left h.1,ite_eq_left h.2,sum_eq_single_of_mem (x-u) (mem_range.mpr (by omega))]
      · simp [moved,box,show i ≤ x-u by omega,show x-u-i < W by omega,show u+(x-u)=x by omega]
      intro a _ hn
      rw [ite_eq_right (show u+a ≠ x by omega),mul_zero]
    have he : (if i ≤ x then (if x-i+1-W ≤ u ∧ u < x-i+1 then (1:ℝ) else 0) else 0) = 0 := by
      split_ifs <;> first | rfl | omega
    rw [he]
    apply sum_eq_zero
    intro a _
    unfold moved box
    split_ifs <;> simp
    omega
  simp_rw [step]
  unfold moved profile
  split
  · exact sum_boole ..
  simp

theorem load_blend (B : Finset ℕ) (W p : ℕ) (hi : i ≤ T) (x : ℕ) :
    load B (range (W+T)) (blend (box W) p T i) x = blend (profile B W) p T i x := by
  have z : load B (range (W+T)) (box W) x = profile B W x := by
    have hh (f : ℕ → ℝ) : moved f 0 = f := by funext a; simp [moved]
    simpa only [hh] using load_moved B W (Nat.zero_le T) x
  have eq : load B (range (W+T)) (blend (box W) p T i) x =
      p * load B (range (W+T)) (box W) x +
      p * load B (range (W+T)) (moved (box W) T) x +
      load B (range (W+T)) (moved (box W) i) x := by
    simp only [load,blend,add_mul,mul_assoc,sum_add_distrib,←mul_sum]
  rw [eq,z,load_moved B W (le_refl T),load_moved B W hi]
  rfl

theorem profile_stop (h : ∀ b ∈ B, b < N) (W : ℕ) : Stops (N+W) (profile B W) := by
  intro x hx
  have he : B.filter (fun b => x+1-W ≤ b ∧ b < x+1) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨hb,h₁,_⟩ := mem_filter.mp hb
    have := h b hb
    omega
  rw [profile,he,card_empty,Nat.cast_zero]

theorem profile_mass (h : ∀ b ∈ B, b < N) (W : ℕ) :
    mass (N+W) (profile B W) = W*(B.card:ℝ) := by
  unfold mass profile
  simp only [←sum_boole]
  rw [sum_comm]
  have eq (b : ℕ) (hb : b ∈ B) :
      (∑ x ∈ range (N+W), if x+1-W ≤ b ∧ b < x+1 then (1:ℝ) else 0) = W := by
    have hh := h b hb
    have hf : (range (N+W)).filter (fun x => x+1-W ≤ b ∧ b < x+1) = Ico b (b+W) := by
      ext x
      simp only [mem_filter,mem_range,mem_Ico]
      omega
    rw [sum_boole,hf]
    simp
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,mul_comm]

end
end ThreeWindows

#print axioms ThreeWindows.box_sum
#print axioms ThreeWindows.blend_weight
#print axioms ThreeWindows.blend_range
#print axioms ThreeWindows.load_moved
#print axioms ThreeWindows.load_blend
#print axioms ThreeWindows.profile_stop
#print axioms ThreeWindows.profile_mass
