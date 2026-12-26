import Mathlib

/-! The traceless Gaussian matrix problem. Q is minus the determinant.
All analytic hypotheses are explicit arguments. -/
namespace GaussianTrace
abbrev G := GaussianInt
def ρ : G := ⟨1,1⟩
def red : G →+* ZMod 2 := Zsqrtd.lift ⟨1, by decide⟩

lemma red_cases (a : G) : red a = 0 ∨ red a = 1 := by
  generalize red a = u
  revert u
  decide

lemma red_sq (a : G) : red (a^2) = red a := by
  rw [map_pow]
  rcases red_cases a with h | h <;> simp [h]

lemma ram (a : G) : ρ ∣ a ↔ red a = 0 := by
  constructor
  · rintro ⟨x,rfl⟩
    rw [map_mul,show red ρ = 0 by decide,zero_mul]
  intro h
  have he : (2:ℤ) ∣ a.re+a.im := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_add]
    change (a.re : ZMod 2) + a.im * 1 = 0 at h
    rwa [mul_one] at h
  obtain ⟨t,ht⟩ := he
  refine ⟨⟨t,a.im-t⟩,?_⟩
  apply Zsqrtd.ext <;> simp [ρ,Zsqrtd.re_mul,Zsqrtd.im_mul]; omega

theorem ram_prime : Prime ρ := by
  refine ⟨by decide,?_,?_⟩
  · intro h
    have hu := h.map red
    rw [show red ρ = 0 by decide] at hu
    exact not_isUnit_zero hu
  · intro a b
    rw [ram,ram,ram,map_mul,mul_eq_zero]
    exact id

lemma prime_neg (p : G) : Prime (-p) ↔ Prime p :=
  (show Associated (-p) p from ⟨-1,by simp⟩).prime_iff

def Q (z u v : G) := z^2+u*v
def Split (z u v : G) : Prop :=
  ∃ x a c : G, Prime (Q x a c) ∧ Prime (Q (z-x) (u-a) (v-c))

/-- Determinant interpretation of the quadratic form. -/
theorem traceless_det (z u v : G) :
    Matrix.det !![z, u; v, -z] = -Q z u v := by
  rw [Matrix.det_fin_two]
  simp [Q]
  ring

theorem split_iff_determinants (z u v : G) :
    Split z u v ↔ ∃ x a c : G,
      Prime (Matrix.det !![x, a; c, -x]) ∧
      Prime (Matrix.det !![z-x, u-a; v-c, -(z-x)]) := by
  simp only [Split, traceless_det, prime_neg]

def Exceptional (z u v : G) : Prop := red z = 1 ∧ red u = 0 ∧ red v = 0

lemma parity {z u v : G} (he : Exceptional z u v) (x a c : G) :
    red (Q (z-x) (u-a) (v-c)) = 1 - red (Q x a c) := by
  obtain ⟨hz,hu,hv⟩ := he
  unfold Q
  rw [map_add,red_sq,map_mul,map_sub,map_sub,map_sub,hz,hu,hv,
      map_add,red_sq,map_mul]
  rcases red_cases a with ha|ha <;> rcases red_cases c with hc|hc <;>
    rcases red_cases x with hx|hx <;> rw [ha,hc,hx] <;> decide

theorem forced {z u v : G} (he : Exceptional z u v) : Split z u v ↔
    ∃ x a c : G, Associated ρ (Q x a c) ∧ Prime (Q (z-x) (u-a) (v-c)) := by
  constructor
  · rintro ⟨x,a,c,h,k⟩
    rcases red_cases (Q x a c) with ht|ht
    · exact ⟨x,a,c,(ram_prime.associated_of_dvd h ((ram _).mpr ht)),k⟩
    have hd := (ram _).mpr ((parity he x a c).trans (by rw [ht,sub_self]))
    exact ⟨z-x,u-a,v-c,ram_prime.associated_of_dvd k hd,by simpa using h⟩
  · rintro ⟨x,a,c,h,k⟩
    exact ⟨x,a,c,h.prime_iff.mp ram_prime,k⟩

theorem transpose {z u v : G} (h : Split z u v) : Split z v u := by
  obtain ⟨x,a,c,h,k⟩ := h
  exact ⟨x,c,a,by simpa [Q,mul_comm] using h,by simpa [Q,mul_comm] using k⟩

theorem flip {z u v : G} (h : Split z (-u) (-v)) : Split z u v := by
  obtain ⟨x,a,c,h,k⟩ := h
  refine ⟨x,-a,-c,by simpa [Q] using h,?_⟩
  convert k using 1
  unfold Q
  ring

def shear (z u v k : G) := v+2*z*k-u*k^2
theorem lift_shear {z u v k : G} (h : Split (z-k*u) u (shear z u v k)) :
    Split z u v := by
  obtain ⟨x,a,c,h,k'⟩ := h
  refine ⟨x+k*a,a,shear x a c (-k),?_,?_⟩
  · convert h using 1
    unfold Q shear
    ring
  · convert k' using 1
    unfold Q shear
    ring

def H (z u v s : G) :=
  (z-(1+(u-1)*s))^2 + v + 2*s + (u-1)*s^2

lemma expansion (z u v s : G) : H z u v s =
    (z-1)^2+v + (2-2*(z-1)*(u-1))*s + u*(u-1)*s^2 := by
  unfold H
  ring

def Pair (z u v : G) : Prop :=
  ∃ s p y : G, Prime p ∧ Prime (1+(u-1)*y) ∧ p+y = H z u v s

theorem pair_iff (z u v : G) : Pair z u v ↔
    ∃ s c : G, Prime (Q (z-(1+(u-1)*s)) 1 c) ∧
      Prime (Q (1+(u-1)*s) (u-1) (v-c)) := by
  constructor
  · rintro ⟨s,p,y,hp,hq,he⟩
    refine ⟨s,p-(z-(1+(u-1)*s))^2,?_,?_⟩
    · simpa [Q] using hp
    · convert hq using 1
      unfold H at he
      unfold Q
      linear_combination -(u-1)*he
  · rintro ⟨s,c,h,k⟩
    refine ⟨s,_,v-c+2*s+(u-1)*s^2,h,?_,?_⟩
    · convert k using 1
      unfold Q
      ring
    · unfold Q H
      ring

theorem from_pair {z u v : G} (h : Pair z u v) : Split z u v := by
  obtain ⟨s,c,h,k⟩ := (pair_iff ..).mp h
  exact ⟨_,1,c,h,by simpa using k⟩

def Regular (z u v : G) :=
  u ≠ 0 ∧ u ≠ 1 ∧ (red u = 1 ∨ (red z = 0 ∧ red v = 0))

def Correlation : Prop := ∀ z u v, Regular z u v → Pair z u v

theorem regular_split (hp : Correlation) {z u v : G} (he : ¬Exceptional z u v) :
    Split z u v := by
  have solve (x a c : G) (ha : a ≠ 0)
      (h : red a = 1 ∨ (red x = 0 ∧ red c = 0)) : Split x a c := by
    by_cases h1 : a = 1
    · subst a
      apply flip
      exact from_pair (hp _ _ _ ⟨by decide,by decide,.inl (by decide)⟩)
    exact from_pair (hp _ _ _ ⟨ha,h1,h⟩)
  have nz (x : G) (hx : red x = 1) : x ≠ 0 := by
    intro h
    simp [h] at hx
  rcases red_cases u with hu|hu
  case inr => exact solve z u v (nz _ hu) (.inl hu)
  rcases red_cases v with hv|hv
  case inr => exact transpose (solve z v u (nz _ hv) (.inl hv))
  have hz := (red_cases z).resolve_right (fun h => he ⟨h,hu,hv⟩)
  by_cases hu' : u = 0
  case neg => exact solve z u v hu' (.inr ⟨hz,hv⟩)
  by_cases hv' : v = 0
  case neg => exact transpose (solve z v u hv' (.inr ⟨hz,hu⟩))
  subst u v
  by_cases hz' : z = 0
  · subst z
    exact ⟨0,1,ρ,by simpa [Q] using ram_prime,by simpa [Q] using ram_prime⟩
  apply lift_shear (k:=1)
  apply transpose
  simpa [shear] using solve z (2*z) 0 (mul_ne_zero (by decide) hz') (.inr ⟨hz,map_zero _⟩)

end GaussianTrace
