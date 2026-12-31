import TrChoice

/-! Energy of the mixture, with an L¹ error for points above the main cap. -/
namespace ThreeWindows
open Finset
noncomputable section

def moved (f : ℕ → ℝ) (a x : ℕ) : ℝ := if a ≤ x then f (x-a) else 0

def blend (f : ℕ → ℝ) (p T i : ℕ) (x : ℕ) :=
  p * f x + p * moved f T x + moved f i x

def energy (m : ℕ) (f : ℕ → ℝ) := ∑ x ∈ range m, f x ^ 2

variable {n : ℕ} {f g : ℕ → ℝ} {E C X : ℝ}

theorem moved_dot (stop : Stops n f) {T a b : ℕ} (hab : a ≤ b) (hT : b ≤ T) :
    ∑ x ∈ range (n+T), moved f a x * moved f b x = autocorr n f (b-a) := by
  let v := fun x => moved f a x * moved f b x
  let w := fun x => f x * f (x+(b-a))
  have hw : Stops n w := by
    intro x hx
    simp only [w, stop x hx, zero_mul]
  have hl : ∑ x ∈ range b, v x = 0 := by
    apply sum_eq_zero
    intro x hx
    unfold v moved
    rw [ite_eq_right (not_le.mpr (mem_range.mp hx)),mul_zero]
  change (∑ x ∈ range (n+T), v x) = mass n w
  conv_lhs => rw [show n+T=b+(n+T-b) by omega, sum_range_add, hl, zero_add]
  rw [← hw.extend (show n ≤ n+T-b by omega)]
  apply sum_congr rfl
  intro x _
  simp only [w,v,moved,ite_eq_left (show b ≤ b+x by omega),ite_eq_left (show a ≤ b+x by omega),
    show b+x-a = x+(b-a) by omega, Nat.add_sub_cancel_left, mul_comm]

theorem expansion (stop : Stops n f) (p : ℕ) {T i : ℕ} (hi : i ≤ T) :
    energy (n+T) (blend f p T i) =
      (2*(p:ℝ)^2 + 1) * autocorr n f 0 +
       2*(p:ℝ) * (p * autocorr n f T + autocorr n f i + autocorr n f (T-i)) := by
  have e (x : ℕ) : (blend f p T i x)^2 =
      (p:ℝ)^2 * (moved f 0 x * moved f 0 x) +
      (p:ℝ)^2 * (moved f T x * moved f T x) + moved f i x * moved f i x +
      2 * p * (p * (moved f 0 x * moved f T x) +
        moved f 0 x * moved f i x + moved f i x * moved f T x) := by
    have h0 : moved f 0 x = f x := by simp [moved]
    rw [h0, blend]
    ring
  unfold energy
  simp_rw [e]
  simp only [sum_add_distrib, ← mul_sum]
  rw [moved_dot stop (le_refl 0) (Nat.zero_le T),moved_dot stop (le_refl T) (le_refl T),
    moved_dot stop (le_refl i) hi,moved_dot stop (Nat.zero_le T) (le_refl T),
    moved_dot stop (Nat.zero_le i) hi,moved_dot stop hi (le_refl T)]
  simp only [Nat.sub_self, Nat.sub_zero]
  ring

theorem corr_clip (stop : Stops n f) (sg : Stops n g) (he : 0 ≤ E)
    (hb : ∀ x, 0 ≤ g x ∧ g x ≤ f x ∧ f x ≤ E)
    (hex : mass n f - mass n g ≤ X) (t : ℕ) :
    autocorr n f t ≤ autocorr n g t + 2*E*X := by
  let r := fun x => f x - g x
  have sr : Stops n r := by intro x hx; simp only [r, stop x hx, sg x hx, sub_self]
  have pr : ∀ x, 0 ≤ r x := fun x => sub_nonneg.mpr (hb x).2.1
  have hr : mass n r ≤ X := by simpa only [r, mass, sum_sub_distrib] using hex
  have rt := (shift_mass_le sr pr t n).trans hr
  have step (x : ℕ) : f x * f (x+t) ≤ g x * g (x+t) + E * r x + E * r (t+x) := by
    have u := mul_le_mul_of_nonneg_left (hb (x+t)).2.2 (pr x)
    have v := mul_le_mul_of_nonneg_left ((hb x).2.1.trans (hb x).2.2) (pr (x+t))
    rw [Nat.add_comm t x]
    unfold r at *
    linarith only [u,v]
  have h := sum_le_sum (s := range n) (fun x _ => step x)
  simp only [sum_add_distrib, ← mul_sum] at h
  unfold mass at hr
  unfold autocorr
  linarith only [h,mul_le_mul_of_nonneg_left hr he,mul_le_mul_of_nonneg_left rt he]

theorem energy_loss (stop : Stops n f) (sg : Stops n g) (he : 0 ≤ E)
    (hb : ∀ x, 0 ≤ g x ∧ g x ≤ f x ∧ f x ≤ E)
    (hc : ∀ x, g x ≤ C) (hex : mass n f - mass n g ≤ X)
    (p : ℕ) {T i : ℕ} (hi : i ≤ T) :
    energy (n+T) (blend f p T i) + 2*p*(p*loss n g C T + loss n g C i + loss n g C (T-i)) ≤
      (2*(p:ℝ)+1)^2 * (C * mass n g + 2*E*X) := by
  rw [expansion stop p hi]
  have h := corr_clip stop sg he hb hex
  have hz := loss_nonneg n (fun x => ⟨(hb x).1,hc x⟩) 0
  unfold loss at *
  have u : autocorr n f 0 ≤ C * mass n g + 2*E*X := by linarith only [h 0,hz]
  have hp : 0 ≤ (p:ℝ) := Nat.cast_nonneg _
  linarith only [mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 2*(p:ℝ)^2+1),
    mul_le_mul_of_nonneg_left (h T) (sq_nonneg (p:ℝ)),
    mul_le_mul_of_nonneg_left (h i) hp, mul_le_mul_of_nonneg_left (h (T-i)) hp]

theorem choose_energy (stop : Stops n f) (sg : Stops n g) (he : 0 ≤ E) (hC : 0 ≤ C)
    (hb : ∀ x, 0 ≤ g x ∧ g x ≤ f x ∧ f x ≤ E)
    (hc : ∀ x, g x ≤ C) (hex : mass n f - mass n g ≤ X) (p T : ℕ) :
    ∃ i ≤ T, ((p:ℝ)+1)*(T+1)*energy (n+T) (blend f p T i) ≤
      ((p:ℝ)+1)*((2*p+1)^2*(T+1) - 4*p*T)*(C*mass n f) +
      ((p:ℝ)+1)*(T+1)*(2*p+1)^2*(2*E*X) + 2*p*(mass n f)^2 := by
  obtain ⟨i,hi,hd⟩ := triangle_choice sg (fun x => ⟨(hb x).1,hc x⟩) p T
  have h := energy_loss stop sg he hb hc hex p hi
  have hh : mass n g ≤ mass n f := sum_le_sum fun x _ => (hb x).2.1
  have hn : 0 ≤ mass n g := sum_nonneg fun x _ => (hb x).1
  have hsq := pow_le_pow_left₀ hn hh 2
  have hcoef : 0 ≤ ((p:ℝ)+1)*((2*p+1)^2*(T+1) - 4*p*T) := by
    rw [show (2*(p:ℝ)+1)^2*(T+1)-4*p*T = (4*(p:ℝ)^2+1)*T+(2*p+1)^2 by ring]
    positivity
  refine ⟨i,hi,?_⟩
  linarith only [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*(p:ℝ)),
    mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((p:ℝ)+1)*(T+1)),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hC) hcoef,
    mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2*(p:ℝ))]

end
end ThreeWindows

#print axioms ThreeWindows.moved_dot
#print axioms ThreeWindows.expansion
#print axioms ThreeWindows.corr_clip
#print axioms ThreeWindows.energy_loss
#print axioms ThreeWindows.choose_energy
