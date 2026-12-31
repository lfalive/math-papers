import TrFixed
import TrRates

/-! Consequences of the interval assumptions, for a freely chosen admissible length. -/
namespace ThreeWindows
open Finset
noncomputable section

variable {N W l : ℕ} {B : Finset ℕ} {Y : ℝ}

theorem Bounds.total (h : Bounds N B Y) :
    (B.card:ℝ) ≤ 3683002247/1000000000 * Y := by
  have hn := h.large
  have hn' : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hy : 0 ≤ Y := by linarith only [h.size]
  have ha := h.head 0 (edge N) le_rfl
  have hb := h.all (edge N) N
  have e : B.filter (fun m => edge N ≤ m ∧ m < N) = B.filter (fun m => ¬ m < edge N) := by
    ext m
    simp only [mem_filter,not_lt]
    exact ⟨fun q => ⟨q.1,q.2.1⟩,fun q => ⟨q.1,q.2,h.support _ q.1⟩⟩
  rw [e] at hb
  simp only [Nat.zero_le,true_and,Nat.sub_zero] at ha
  have eq : ((B.filter fun m => m < edge N).card:ℝ) +
      ((B.filter fun m => ¬ m < edge N).card:ℝ) = B.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := B) (fun m => m < edge N)
  have hq : N - edge N = N/100000 := by unfold edge; omega
  rw [hq] at hb
  have he : (edge N:ℝ) = N - ((N/100000:ℕ):ℝ) := Nat.cast_sub (by omega)
  rw [he] at ha
  apply le_of_mul_le_mul_left _ hn'
  linarith only [ha,hb,congrArg ((N:ℝ) * ·) eq,
    mul_le_mul_of_nonneg_right (sizes hn).2.2.2.2 hy,mul_nonneg hn'.le hy]

def ratio : ℝ := 1/100 - 1/400000 - 1/1000000000000

theorem span_size (hn : 1000000000000 ≤ N) : ratio * N ≤ span N ∧ 100*(span N:ℝ) ≤ N := by
  have a : 3999*N ≤ 400000 * (span N + 1) := by unfold span; omega
  have b : 100*span N ≤ N := by unfold span; omega
  have a' : 3999*(N:ℝ) ≤ 400000 * (span N + 1) := by exact_mod_cast a
  have h : (1000000000000:ℝ) ≤ N := by exact_mod_cast hn
  exact ⟨by unfold ratio; linarith only [a',h],by exact_mod_cast b⟩

theorem Bounds.bulk (h : Bounds N B Y) (hm : Y ≤ B.card) :
    75/4 * (mainCap*width N*Y/N) * span N ≤
      mass (N+width N) (capped B (width N) (mainCap*width N*Y/N)) := by
  have hn := h.large
  have hn' : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hy : 0 ≤ Y := by linarith only [h.size]
  have hx := h.clipping
  rw [profile_mass h.support] at hx
  have hv : 75/4*mainCap*span N ≤ (1-excess)*N := by
    unfold mainCap excess
    linarith only [(span_size hn).2,hn']
  have hw := mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (width N:ℝ)*Y)
  have hu : 75/4*(mainCap*width N*Y/N)*span N ≤ (1-excess)*(width N*Y) := by
    rw [←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hn']
    linarith only [hw]
  unfold capped
  linarith only [hx,hu,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (width N))]

theorem envelope_scale {A : Finset ℕ} {c e x b d : ℝ}
    (hn : 0 < N) (hy : 0 ≤ Y) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hd : d * N ≤ l) (hm : (B.card:ℝ) ≤ b*Y)
    (hx : W*(B.card:ℝ) - mass (N+W) (capped B W (c*W*Y/N)) ≤ x*W*Y)
    (hf : cost B A + (c*W*Y/N)^2*l/2 ≤ (c*W*Y/N)*(W*B.card) +
      e*W*Y/N*(W*B.card - mass (N+W) (capped B W (c*W*Y/N)))) :
    (N:ℝ)*cost B A ≤ (c*b + e*x - c^2*d/2)*(W*Y)^2 := by
  have hn' : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have u := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ c*W*Y/N*W)
  have v := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ e*W*Y/N)
  have w := mul_le_mul_of_nonneg_left hd (sq_nonneg (c*W*Y/N))
  have hi : cost B A ≤ (c*W*Y/N)*(W*(b*Y)) + (e*W*Y/N)*(x*W*Y) -
      (c*W*Y/N)^2*(d*N)/2 := by linarith only [hf,u,v,w]
  refine (mul_le_mul_of_nonneg_left hi hn'.le).trans_eq ?_
  field_simp

end
end ThreeWindows

#print axioms ThreeWindows.Bounds.total
#print axioms ThreeWindows.span_size
#print axioms ThreeWindows.Bounds.bulk
#print axioms ThreeWindows.envelope_scale
