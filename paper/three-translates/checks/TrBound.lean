import TrSelect

/-! Explicit windows for the two available interval envelopes. -/
namespace ThreeWindows
open Finset
noncomputable section

def width (N : ℕ) := N/400000+1
def span (N : ℕ) := N/100 - N/400000
def edge (N : ℕ) := N - N/100000

def mainCap : ℝ := 3683007/1000000
def globalCap : ℝ := 4007653/1000000
def excess : ℝ := 406/100000000

structure Bounds (N : ℕ) (B : Finset ℕ) (Y : ℝ) : Prop where
  large : 1000000000000 ≤ N
  size : 4000000 ≤ Y
  support : ∀ b ∈ B, b < N
  head : ∀ a b : ℕ, b ≤ edge N →
    (N:ℝ) * ((B.filter fun m => a ≤ m ∧ m < b).card:ℝ) ≤
      (3682999/1000000 * ((b-a:ℕ):ℝ) + 2/100000000000*N) * Y
  all : ∀ a b : ℕ,
    (N:ℝ) * ((B.filter fun m => a ≤ m ∧ m < b).card:ℝ) ≤
      (4007649/1000000 * ((b-a:ℕ):ℝ) + 1/100000000000*N) * Y

variable {N : ℕ} {B : Finset ℕ} {Y : ℝ}

theorem sizes (hn : 1000000000000 ≤ N) :
    (N:ℝ) ≤ 400000*width N ∧ 399999*(width N:ℝ) ≤ N ∧
    (N:ℝ) ≤ (100026/1000)*(span N+1) ∧
    (1:ℝ) ≤ (1/1000000000)*(span N+1) ∧
    (100000:ℝ)*(N/100000:ℕ) ≤ N := by
  have a : N ≤ 400000*width N := by unfold width; omega
  have b : 399999*width N ≤ N := by unfold width; omega
  have c : 1000*N ≤ 100026*(span N+1) := by unfold span; omega
  have d : 1000000000 ≤ span N+1 := by unfold span; omega
  have e : 100000*(N/100000) ≤ N := by omega
  refine ⟨by exact_mod_cast a,by exact_mod_cast b,?_,?_,by exact_mod_cast e⟩
  · have u : 1000*(N:ℝ) ≤ 100026*(span N+1) := by exact_mod_cast c
    linarith
  have u : (1000000000:ℝ) ≤ span N+1 := by exact_mod_cast d
  linarith

theorem Bounds.envelopes (h : Bounds N B Y) (x : ℕ) :
    profile B (width N) x ≤ globalCap*width N*Y/N ∧
    (x < edge N → profile B (width N) x ≤ mainCap*width N*Y/N) := by
  have hn := h.large
  have hn' : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hy : 0 ≤ Y := by linarith only [h.size]
  have hw := (sizes hn).1
  have ha : (((x+1-(x+1-width N):ℕ)):ℝ) ≤ width N := Nat.cast_le.mpr (by omega)
  unfold profile
  constructor
  · rw [le_div_iff₀ hn',mul_comm _ (N:ℝ)]
    apply (h.all _ _).trans
    apply mul_le_mul_of_nonneg_right _ hy
    unfold globalCap
    linarith only [ha,hw]
  intro hx
  rw [le_div_iff₀ hn',mul_comm _ (N:ℝ)]
  apply (h.head _ _ hx).trans
  apply mul_le_mul_of_nonneg_right _ hy
  unfold mainCap
  linarith only [ha,hw]

theorem Bounds.clipping (h : Bounds N B Y) :
    mass (N+width N) (profile B (width N)) -
    mass (N+width N) (fun x => min (profile B (width N) x) (mainCap*width N*Y/N)) ≤
    excess*width N*Y := by
  have hn := h.large
  have hn' : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hy : 0 ≤ Y := by linarith only [h.size]
  let W := width N
  let C := mainCap*W*Y/N
  let E := globalCap*W*Y/N
  let r := fun x => profile B W x - min (profile B W x) C
  have he : C ≤ E := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by norm_num [mainCap,globalCap] : mainCap ≤ globalCap) (Nat.cast_nonneg _)) hy) hn'.le
  have hr : ∑ x ∈ range (edge N), r x = 0 := by
    apply sum_eq_zero
    intro x hx
    have hu : profile B W x ≤ C := (h.envelopes x).2 (mem_range.mp hx)
    exact sub_eq_zero.mpr (min_eq_left hu).symm
  have hu : ∀ x, r x ≤ E-C := by
    intro x
    unfold r
    rcases le_total (profile B W x) C with hx|hx
    · rw [min_eq_left hx,sub_self]
      exact sub_nonneg.mpr he
    rw [min_eq_right hx]
    exact sub_le_sub (h.envelopes x).1 le_rfl
  unfold mass
  rw [←sum_sub_distrib]
  change (∑ x ∈ range (N+W), r x) ≤ _
  rw [show N+W = edge N + (N/100000+W) by unfold edge; omega, sum_range_add,hr,zero_add]
  refine (sum_le_card_nsmul _ _ (E-C) (fun x _ => hu _)).trans ?_
  rw [card_range,nsmul_eq_mul,Nat.cast_add]
  have hsize := sizes hn
  have hv : (((N/100000:ℕ):ℝ) + W) * (globalCap-mainCap) ≤ N*excess := by
    unfold globalCap mainCap excess W
    linarith only [hsize.2.1,hsize.2.2.2.2,Nat.cast_nonneg (α := ℝ) N]
  unfold E C
  change _ ≤ excess * W * Y
  rw [← sub_div, ← mul_div_assoc, div_le_iff₀ hn']
  linarith only [mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (W:ℝ)*Y)]

end
end ThreeWindows

#print axioms ThreeWindows.sizes
#print axioms ThreeWindows.Bounds.envelopes
#print axioms ThreeWindows.Bounds.clipping
