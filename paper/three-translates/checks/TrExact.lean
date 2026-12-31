import TrSlope
import TrEnergy

/-! The exact estimate for the weights 2, 1, 3, before selecting distinct shifts. -/
namespace ThreeWindows
open Finset
noncomputable section

def triple (f : ℕ → ℝ) (t u x : ℕ) : ℝ := 2*f x + moved f u x + 3*moved f t x

variable {n T t u : ℕ} {f g : ℕ → ℝ} {C E : ℝ}

theorem rescale (sg : Stops n g) (hC : 0 < C) (hb : ∀ x, 0 ≤ g x ∧ g x ≤ C)
    (hm : 75/4*C*T ≤ mass n g) :
    ∃ t ≤ T, ∃ u ≤ t, 18*C^2*T ≤
      12*loss n g C t + 6*loss n g C (t-u) + 4*loss n g C u := by
  let v (x) := g x / C
  have sv : Stops n v := by intro x hx; simp [v,sg x hx]
  have hv (x) : 0 ≤ v x ∧ v x ≤ 1 :=
    ⟨div_nonneg (hb x).1 hC.le, (div_le_one hC).mpr (hb x).2⟩
  have he : mass n v = mass n g / C := by simp only [mass,v,div_eq_mul_inv,sum_mul]
  have hm' : 75/4*(T:ℝ) ≤ mass n v := by rw [he,le_div_iff₀ hC]; linarith only [hm]
  have hL (i : ℕ) : C^2 * loss n v 1 i = loss n g C i := by
    simp only [loss_eq, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    unfold v
    field_simp
  obtain ⟨t,ht,u,hu,hs⟩ := sharp_choice sv hv hm'
  refine ⟨t,ht,u,hu,?_⟩
  rw [← hL,← hL,← hL]
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg C)]

theorem triple_expand (stop : Stops n f) (ht : t ≤ T) (hu : u ≤ t) :
    energy (n+T) (triple f t u) =
      14 * autocorr n f 0 + 12 * autocorr n f t +
      6 * autocorr n f (t-u) + 4 * autocorr n f u := by
  have e (x) : (triple f t u x)^2 =
      4*(moved f 0 x * moved f 0 x) + moved f u x * moved f u x +
      9*(moved f t x * moved f t x) + 12*(moved f 0 x * moved f t x) +
      6*(moved f u x * moved f t x) + 4*(moved f 0 x * moved f u x) := by
    rw [show moved f 0 x = f x by simp [moved],triple]
    ring
  unfold energy
  simp_rw [e]
  simp only [sum_add_distrib, ← mul_sum]
  rw [moved_dot stop (le_refl 0) (Nat.zero_le T),moved_dot stop (le_refl u) (hu.trans ht),
    moved_dot stop (le_refl t) ht,moved_dot stop (Nat.zero_le t) ht,
    moved_dot stop hu ht,moved_dot stop (Nat.zero_le u) (hu.trans ht)]
  simp only [Nat.sub_self, Nat.sub_zero]
  ring

theorem sharp_cut (stop : Stops n f) (sg : Stops n g) (hC : 0 < C)
    (hb : ∀ x, 0 ≤ g x ∧ g x ≤ C ∧ g x ≤ f x ∧ f x ≤ E) (t : ℕ) :
    autocorr n f t + loss n g C t ≤ C*mass n f + E*(mass n f - mass n g) := by
  let r (x) := f x - g x
  have sr : Stops n r := by intro x hx; simp only [r, stop x hx,sg x hx,sub_self]
  have pr : ∀ x, 0 ≤ r x := fun x => sub_nonneg.mpr (hb x).2.2.1
  have hr : mass n r = mass n f - mass n g := by simp only [mass,r,sum_sub_distrib]
  have ht := shift_mass_le sr pr t n
  have step (x) : f x * f (x+t) ≤ g x * g (x+t) + E * r x + C * r (t+x) := by
    have u := mul_le_mul_of_nonneg_left (hb (x+t)).2.2.2 (pr x)
    have v := mul_le_mul_of_nonneg_left (hb x).2.1 (pr (x+t))
    rw [Nat.add_comm t x]
    unfold r at *
    linarith only [u,v]
  have h := sum_le_sum (s := range n) (fun x _ => step x)
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [hr] at ht
  unfold loss autocorr
  change ∑ x ∈ range n, r x = mass n f - mass n g at hr
  linarith only [h,mul_le_mul_of_nonneg_left ht hC.le,congrArg (E * ·) hr]

theorem exact_energy (stop : Stops n f) (sg : Stops n g) (hC : 0 < C)
    (hb : ∀ x, 0 ≤ g x ∧ g x ≤ C ∧ g x ≤ f x ∧ f x ≤ E)
    {l : ℕ} (hl : l ≤ T) (hm : 75/4*C*l ≤ mass n g) :
    ∃ t ≤ l, ∃ u ≤ t,
      energy (n+T) (triple f t u) + 14*loss n g C 0 + 18*C^2*l ≤
      36*(C*mass n f + E*(mass n f - mass n g)) := by
  obtain ⟨t,ht,u,hu,hs⟩ := rescale sg hC (fun x => ⟨(hb x).1,(hb x).2.1⟩) hm
  have h := sharp_cut stop sg hC hb
  refine ⟨t,ht,u,hu,?_⟩
  rw [triple_expand stop (ht.trans hl) hu]
  linarith only [h 0,h t,h (t-u),h u,hs]

end
end ThreeWindows

#print axioms ThreeWindows.rescale
#print axioms ThreeWindows.triple_expand
#print axioms ThreeWindows.sharp_cut
#print axioms ThreeWindows.exact_energy
