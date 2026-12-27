import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Smoothing and cancellation for two dilations in logarithmic coordinates.
Every bound on the data is local to the indicated interval. -/

namespace Kimberling.LogSaving
noncomputable section

def mix (w x y : ℝ) := w*x + (1-w)*y
def walk (w a b : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, z => f z
  | n+1, z => mix w (walk w a b f n (z-a)) (walk w a b f n (z-b))
def band (a b z : ℝ) (n : ℕ) (t : ℝ) := z - n*b ≤ t ∧ t ≤ z - n*a

variable {w a b : ℝ}

lemma var_id (w x y : ℝ) :
    w*(1-w)*(x-y)^2 + (mix w x y)^2 = mix w (x^2) (y^2) := by
  unfold mix
  ring

lemma mono (hw : 0 ≤ w) (hw' : w ≤ 1) {x y s t : ℝ} (hx : x ≤ s) (hy : y ≤ t) :
    mix w x y ≤ mix w s t :=
  add_le_add (mul_le_mul_of_nonneg_left hx hw)
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hw'))

lemma mix_abs (hw : 0 ≤ w) (hw' : w ≤ 1) {x y r : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r) :
    |mix w x y| ≤ r := by
  obtain ⟨x1,x2⟩ := abs_le.mp hx
  obtain ⟨y1,y2⟩ := abs_le.mp hy
  apply abs_le.mpr
  have h1 := mono hw hw' x1 y1
  have h2 := mono hw hw' x2 y2

  unfold mix at *
  constructor <;> linarith only [h1,h2]

lemma mix_sub (w x y s t : ℝ) : mix w x y - mix w s t = mix w (x-s) (y-t) := by
  unfold mix
  ring

lemma energy (hw : 0 ≤ w) (hw' : w ≤ 1) (a b : ℝ) (f : ℝ → ℝ) (n : ℕ) (z : ℝ) :
    ((n:ℝ)+1)*(w*(1-w))*(walk w a b f n (z-a)-walk w a b f n (z-b))^2 +
    (walk w a b f (n+1) z)^2 ≤ walk w a b (fun t => f t ^ 2) (n+1) z := by
  induction n generalizing z with
  | zero => simp only [walk, Nat.cast_zero, zero_add, one_mul, var_id, le_refl]
  | succ n ih =>
    have ih' := mono hw hw' (ih (z-a)) (ih (z-b))
    let g := walk w a b f n
    let x := g (z-a-a) - g (z-a-b)
    let y := g (z-b-a) - g (z-b-b)
    have hc : 0 ≤ w*(1-w) := mul_nonneg hw (sub_nonneg.mpr hw')
    have v : mix w x y ^ 2 ≤ mix w (x^2) (y^2) := by
      rw [← var_id]
      exact le_add_of_nonneg_left (mul_nonneg hc (sq_nonneg _))
    have vm := mul_le_mul_of_nonneg_left v
      (mul_nonneg (show (0:ℝ) ≤ (n:ℝ)+1 by positivity) hc)
    let h := walk w a b f (n+1)
    have he : h (z-a) - h (z-b) = mix w x y := by
      dsimp [h, x, y, g]
      simp only [walk]
      rw [mix_sub, show z-b-a = z-a-b by ring]
    rw [← he] at vm
    have ve := var_id w (h (z-a)) (h (z-b))
    dsimp [x,y,g,h] at vm ve
    rw [walk.eq_2 w a b f z, walk.eq_2 w a b _ z]
    push_cast
    unfold mix at vm ve ih' ⊢
    linarith only [vm, ve, ih']

lemma band_child (hab : a ≤ b) {u z t : ℝ} {n : ℕ}
    (hu : u = a ∨ u = b) (ht : band a b (z-u) n t) :
    band a b z (n+1) t := by
  unfold band at *
  push_cast
  rcases hu with rfl | rfl <;> constructor <;> linarith

lemma walk_bound (hw : 0 ≤ w) (hw' : w ≤ 1) (hab : a ≤ b)
    {f : ℝ → ℝ} {n : ℕ} {z M : ℝ} (hf : ∀ t, band a b z n t → |f t| ≤ M) :
    |walk w a b f n z| ≤ M := by
  induction n generalizing z with
  | zero => exact hf z (by simp [band])
  | succ n ih =>
    rw [walk]
    exact mix_abs hw hw' (ih fun t ht => hf t (band_child hab (.inl rfl) ht))
      (ih fun t ht => hf t (band_child hab (.inr rfl) ht))

lemma smooth (hw : 0 < w) (hw' : w < 1) (hab : a ≤ b)
    {f : ℝ → ℝ} {n : ℕ} {z M R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ t, band a b z (n+1) t → |f t| ≤ M)
    (hm : M^2 ≤ ((n:ℝ)+1)*(w*(1-w))*R^2) :
    |walk w a b f n (z-a)-walk w a b f n (z-b)| ≤ R := by
  have hv := energy hw.le hw'.le a b f n z
  have h2 := walk_bound hw.le hw'.le hab (z := z) (n := n+1)
    (f := fun t => f t ^ 2) (M := M^2) fun t ht => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf t ht) 2
  have hh := (le_add_of_nonneg_right (sq_nonneg _)).trans
    (hv.trans ((le_abs_self _).trans (h2.trans hm)))
  have hc : 0 < ((n:ℝ)+1)*(w*(1-w)) := by
    have : 0 < 1-w := sub_pos.mpr hw'
    positivity
  have h := le_of_mul_le_mul_left hh hc
  rw [← sq_abs] at h
  exact le_of_sq_le_sq h hR

lemma det_step (hw : 0 < w) (hw' : w < 1) (hab : a ≤ b)
    {f : ℝ → ℝ} {n : ℕ} {z M R u : ℝ} (hR : 0 ≤ R) (hu : u = a ∨ u = b)
    (hf : ∀ t, band a b z (n+1) t → |f t| ≤ M)
    (hm : M^2 ≤ ((n:ℝ)+1)*(w*(1-w))*R^2) :
    |walk w a b f (n+1) z - walk w a b f n (z-u)| ≤ R := by
  have h := smooth hw hw' hab hR hf hm
  rw [walk.eq_2 w a b f z]
  have h0 : |(0:ℝ)| ≤ R := by rwa [abs_zero]
  have e (v : ℝ) : mix w v v = v := by unfold mix; ring
  conv => lhs; arg 1; rhs; rw [← e (walk w a b f n (z-u))]
  rw [mix_sub]
  rcases hu with rfl | rfl
  · rw [sub_self]
    exact mix_abs hw.le hw'.le h0 (by rwa [abs_sub_comm])
  · rw [sub_self]
    exact mix_abs hw.le hw'.le h h0

lemma det_walk (hw : 0 < w) (hw' : w < 1) (hab : a ≤ b)
    {f : ℝ → ℝ} {n p : ℕ} {z M R u : ℝ} (hR : 0 ≤ R) (hu : u = a ∨ u = b)
    (hf : ∀ t, band a b z (n+p) t → |f t| ≤ M)
    (hm : M^2 ≤ ((n:ℝ)+1)*(w*(1-w))*R^2) :
    |walk w a b f (n+p) z - walk w a b f n (z-p*u)| ≤ p*R := by
  induction p generalizing z with
  | zero => simp
  | succ p ih =>
    have hc : 0 ≤ w*(1-w) := mul_nonneg hw.le (sub_nonneg.mpr hw'.le)
    have hh : M^2 ≤ (((n+p:ℕ):ℝ)+1)*(w*(1-w))*R^2 := by
      refine hm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ hc) (sq_nonneg _))
      push_cast
      exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
    rw [← Nat.add_assoc] at hf ⊢
    have hstep := det_step hw hw' hab hR hu hf hh
    have hrem := ih (z := z-u) fun t ht => hf t (band_child hab hu ht)
    push_cast
    rw [show z - ((p:ℝ)+1)*u = z-u-p*u by ring,
      show ((p:ℝ)+1)*R = R+p*R by ring]
    exact (abs_sub_le _ _ _).trans (add_le_add hstep hrem)

lemma parallel (hw : 0 ≤ w) (hw' : w ≤ 1) (hab : a ≤ b)
    {f : ℝ → ℝ} {n : ℕ} {z r s E : ℝ}
    (hf : ∀ t, band a b z n t → |f (t-r)-f (t-s)| ≤ E) :
    |walk w a b f n (z-r) - walk w a b f n (z-s)| ≤ E := by
  induction n generalizing z with
  | zero => exact hf z (by simp [band])
  | succ n ih =>
    rw [walk.eq_2 w a b f (z-r), walk.eq_2 w a b f (z-s), mix_sub,
      show z-r-a = z-a-r by ring, show z-s-a = z-a-s by ring,
      show z-r-b = z-b-r by ring, show z-s-b = z-b-s by ring]
    exact mix_abs hw hw' (ih (z := z-a) fun t ht => hf t (band_child hab (.inl rfl) ht))
      (ih (z := z-b) fun t ht => hf t (band_child hab (.inr rfl) ht))

lemma diff (hw : 0 < w) (hw' : w < 1) (hab : a ≤ b)
    {f : ℝ → ℝ} {n p q : ℕ} {z M R E : ℝ} (hR : 0 ≤ R)
    (hp : ∀ t, band a b z (n+p) t → |f t| ≤ M)
    (hq : ∀ t, band a b z (n+q) t → |f t| ≤ M)
    (hm : M^2 ≤ ((n:ℝ)+1)*(w*(1-w))*R^2)
    (he : ∀ t, band a b z n t → |f (t-p*a)-f (t-q*b)| ≤ E) :
    |walk w a b f (n+p) z - walk w a b f (n+q) z| ≤ ((p:ℝ)+q)*R+E := by
  have hp' := det_walk hw hw' hab hR (.inl rfl) hp hm
  have hq' := det_walk hw hw' hab hR (.inr rfl) hq hm
  rw [abs_sub_comm] at hq'
  have he' := parallel hw.le hw'.le hab he
  rw [show ((p:ℝ)+q)*R+E = p*R+(E+q*R) by ring]
  exact (abs_sub_le _ _ _).trans (add_le_add hp'
    ((abs_sub_le _ _ _).trans (add_le_add he' hq')))

/-- Cancellation takes either orientation of the two signs. -/
theorem cancel (hw : 0 < w) (hw' : w < 1) (hab : a ≤ b)
    {f : ℝ → ℝ} {n p q : ℕ} {z M R E U s : ℝ} (hR : 0 ≤ R)
    (hp : ∀ t, band a b z (n+p) t → |f t| ≤ M)
    (hq : ∀ t, band a b z (n+q) t → |f t| ≤ M)
    (hm : M^2 ≤ ((n:ℝ)+1)*(w*(1-w))*R^2)
    (he : ∀ t, band a b z n t → |f (t-p*a)-f (t-q*b)| ≤ E)
    (hs : |s| = 1)
    (hl : |f z - s * walk w a b f (n+p) z| ≤ U)
    (hr : |f z + s * walk w a b f (n+q) z| ≤ U) :
    2*|f z| ≤ ((p:ℝ)+q)*R + E + 2*U := by
  have hd := diff hw hw' hab hR hp hq hm he
  have hd' : |s*(walk w a b f (n+p) z - walk w a b f (n+q) z)| ≤
      ((p:ℝ)+q)*R+E := by rwa [abs_mul, hs, one_mul]
  rw [← abs_of_pos (show (0:ℝ) < 2 by norm_num), ← abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  rw [abs_le] at hd' hl hr ⊢
  constructor <;> linarith only [hd',hl,hr]

#print axioms energy
#print axioms smooth
#print axioms det_walk
#print axioms diff
#print axioms cancel

end
end Kimberling.LogSaving
