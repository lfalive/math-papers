import Pell

/-! A primitive irreducible quadratic for every nonsquare exceptional target.
Admissibility is witnessed by just the three inputs 0, 1, -1. -/
namespace GaussianTrace

def evalQ (a b c t : G) : G := a*t^2+b*t+c
def disc (a b c : G) := b^2-4*a*c
def GoodQuadratic (a b c : G) :=
  a ≠ 0 ∧ ¬ IsSquare (disc a b c) ∧
    ∀ p : G, Prime p → ∃ t : G, ¬ p ∣ evalQ a b c t

def QuadraticPrimes : Prop :=
  ∀ a b c : G, GoodQuadratic a b c → ∃ t, Prime (evalQ a b c t)

def gap (z u v k : G) := 1-shear z v u k

private lemma never_square {z u v : G} (hs : ¬IsSquare (Q z u v)) (k : G) :
    shear z v u k ≠ 0 := by
  intro h
  apply hs
  refine ⟨z-k*v,?_⟩
  unfold shear at h
  unfold Q
  linear_combination v*h

private lemma gap_odd {z u v : G} (he : Exceptional z u v) (k : G) :
    red (gap z u v k) = 1 := by
  unfold gap shear
  rw [map_sub,map_one,map_sub,map_add,map_mul,map_mul,map_mul,he.2.1,he.2.2,
    show red 2 = 0 by decide]
  ring

private lemma four_nonunit {x : G} (hn : x ≠ 0) : ¬ IsUnit (1+4*x) := by
  intro hu
  have hh := (Zsqrtd.norm_eq_one_iff' (by decide) _).mpr hu
  rw [Zsqrtd.norm_def] at hh
  have hr : -1 ≤ (1+4*x).re ∧ (1+4*x).re ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (1+4*x).im]
  have hi : -1 ≤ (1+4*x).im ∧ (1+4*x).im ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (1+4*x).re]
  simp only [Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_mul,Zsqrtd.im_mul,
    show (4:G).re = 4 by decide,show (4:G).im = 0 by decide,
    show (1:G).re = 1 by decide,show (1:G).im = 0 by decide] at hr hi
  apply hn
  apply Zsqrtd.ext <;> change _ = (0:ℤ) <;> omega

/-- Find a prime outside a given nonzero modulus by sampling two concrete shifts. -/
private lemma new_prime {z u v m k : G} (he : Exceptional z u v)
    (hv : v ≠ 0) (hm : m ≠ 0) :
    ∃ t p : G, m ∣ t-k ∧ Prime p ∧ ¬ p ∣ m ∧ p ∣ gap z u v t := by
  let d := gap z u v k
  have hd : d ≠ 0 := by
    intro h
    have hh : red d = 1 := gap_odd he k
    rw [h,map_zero] at hh
    exact zero_ne_one hh
  let f := fun r : G => m*r*(2*(k*v-z)+4*d*m*r*v)
  have hf : ∃ r : G, f r ≠ 0 := by
    by_cases hp : f 1 = 0
    · refine ⟨-1,?_⟩
      intro hn
      have h₁ := (mul_eq_zero.mp hp).resolve_left (mul_ne_zero hm one_ne_zero)
      have h₂ := (mul_eq_zero.mp hn).resolve_left (mul_ne_zero hm (neg_ne_zero.mpr one_ne_zero))
      exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide : (8:G) ≠ 0) hd) hm) hv)
        (by linear_combination h₁-h₂)
    exact ⟨1,hp⟩
  obtain ⟨r,hr⟩ := hf
  let t := k+4*d*m*r
  have ht : gap z u v t = d*(1+4*f r) := by
    dsimp only [t,f,d,gap,shear]
    ring
  have hn : 1+4*f r ≠ 0 := by
    intro h
    have hh := gap_odd he t
    rw [ht,h,mul_zero,map_zero] at hh
    exact zero_ne_one hh
  obtain ⟨p,hp,hdiv⟩ := WfDvdMonoid.exists_irreducible_factor (four_nonunit hr) hn
  have hp' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  refine ⟨t,p,⟨4*d*r,by dsimp [t];ring⟩,hp',?_,?_⟩
  · intro h
    have hh : p ∣ 4*f r := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _
    exact hp'.not_isUnit (isUnit_of_dvd_one (by simpa using dvd_sub hdiv hh))
  rw [ht]
  exact dvd_mul_of_dvd_right hdiv _

private lemma precise {z u v m k p : G} (hp : Prime p) (hm : ¬ p ∣ m)
    (h2 : ¬ p ∣ 2) (hd : ¬ p ∣ Q z u v-v) (hg : p ∣ gap z u v k) :
    ∃ t : G, m ∣ t-k ∧ p ∣ gap z u v t ∧ ¬ p^2 ∣ gap z u v t := by
  by_cases hs : p^2 ∣ gap z u v k
  · let t := k+p*m
    have h : gap z u v t = gap z u v k+p*(m*(2*(k*v-z)+p*m*v)) := by
      dsimp [t,gap,shear]
      ring
    refine ⟨t,⟨p,by dsimp [t];ring⟩,h.symm ▸ dvd_add hg (dvd_mul_right _ _),?_⟩
    intro hh
    rw [h] at hh
    have h₁ := (dvd_add_right hs).mp hh
    rw [sq] at h₁
    have h₂ := (mul_dvd_mul_iff_left hp.ne_zero).mp h₁
    have h₃ := (hp.dvd_or_dvd h₂).resolve_left hm
    have h₄ : p ∣ p*m*v := dvd_mul_of_dvd_left (dvd_mul_right p m) v
    have h₅ := (hp.dvd_or_dvd ((dvd_add_left h₄).mp h₃)).resolve_left h2
    apply hd
    rw [show Q z u v-v = (k*v-z)^2-v*gap z u v k by unfold Q gap shear;ring]
    exact dvd_sub (dvd_pow h₅ (by decide)) (dvd_mul_of_dvd_right hg _)
  exact ⟨k,by simp,hg,hs⟩

private lemma one_factor {x y p : G} (hp : Prime p) (hx : p ∣ x)
    (hxx : ¬ p^2 ∣ x) (hy : ¬ p ∣ y) : ¬ IsSquare (x*y) := by
  rintro ⟨w,hw⟩
  have hh : p ∣ w*w := hw ▸ dvd_mul_of_dvd_left hx y
  have hd := or_self_iff.mp (hp.dvd_or_dvd hh)
  obtain ⟨b,hb⟩ := hx
  obtain ⟨a,ha⟩ := hd
  rw [hb,ha,mul_assoc,mul_mul_mul_comm p a p a, mul_assoc p p] at hw
  have h := mul_left_cancel₀ hp.ne_zero hw
  have h' := (hp.dvd_or_dvd (show p ∣ b*y by rw [h];exact dvd_mul_right _ _)).resolve_right hy
  apply hxx
  rw [hb,sq]
  exact mul_dvd_mul_left _ h'

private lemma good_values {a w v : G} (hw : red w = 1)
    (hv : red v = 0) (hd : v-ρ ∣ w-1) (p : G) (hp : Prime p) :
    ∃ t, ¬ p ∣ evalQ a (-2*w) (w^2+(a-1)*(v-ρ)) t := by
  by_contra! hh
  let c := w^2+(a-1)*(v-ρ)
  have hc : p ∣ c := by simpa [evalQ,c] using hh 0
  have ht : ¬ p ∣ (2:G) := by
    intro h
    have h1 : p ∣ ρ*ρ := by
      rw [show ρ*ρ = 2*(⟨0,1⟩:G) by decide]
      exact dvd_mul_of_dvd_left h _
    obtain ⟨r,hr⟩ := or_self_iff.mp (hp.dvd_or_dvd h1)
    have hu := (ram_prime.irreducible.isUnit_or_isUnit hr).resolve_left hp.not_isUnit
    have hr' : ρ ∣ p := by
      rw [hr]
      obtain ⟨d,hd⟩ := (hu.dvd : r ∣ (1:G))
      exact ⟨d,by rw [mul_assoc,← hd,mul_one]⟩
    have hm := (ram _).mp (hr'.trans hc)
    dsimp [c] at hm
    rw [map_add,red_sq,hw,map_mul,map_sub,map_sub,hv,show red ρ = 0 by decide] at hm
    simp at hm
  have h₁ : p ∣ a-2*w := by
    have h := dvd_sub (hh 1) hc
    convert h using 1
    dsimp [evalQ,c]
    ring
  have h₂ : p ∣ a+2*w := by
    have h := dvd_sub (hh (-1)) hc
    convert h using 1
    dsimp [evalQ,c]
    ring
  have h₃ : p ∣ 2*a := by
    convert dvd_add h₁ h₂ using 1
    ring
  have h₄ := (hp.dvd_or_dvd h₃).resolve_left ht
  have h₅ : p ∣ 2*w := by
    convert dvd_sub h₄ h₁ using 1
    ring
  have h₆ := (hp.dvd_or_dvd h₅).resolve_left ht
  have h₇ := (dvd_add_right (dvd_pow h₆ (by decide : 2 ≠ 0))).mp hc
  have h₈ := (hp.dvd_or_dvd h₇).resolve_left (fun h =>
    hp.not_isUnit (isUnit_of_dvd_one (by simpa using dvd_sub h₄ h)))
  exact hp.not_isUnit (isUnit_of_dvd_one (by simpa using dvd_sub h₆ (h₈.trans hd)))

def reduced (z u v k : G) :=
  GoodQuadratic (shear z v u k) (-2*(z-k*v)) ((z-k*v)^2+(shear z v u k-1)*(v-ρ))

theorem quadratic_exists {z u v : G} (he : Exceptional z u v)
    (hs : ¬ IsSquare (Q z u v)) (hv : v ≠ ρ) :
    ∃ k : G, reduced z u v k := by
  let D := Q z u v
  have hD : red D = 1 := by
    unfold D Q
    rw [map_add,red_sq,he.1,map_mul,he.2.1,zero_mul,add_zero]
  have hn : v ≠ 0 := by
    intro h
    exact hs ⟨z,by rw [Q,h,mul_zero,add_zero,sq]⟩
  have h₁ : D-v ≠ 0 := by
    intro h
    have h' := congrArg red (sub_eq_zero.mp h)
    rw [hD,he.2.2] at h'
    exact one_ne_zero h'
  have h₂ : D-ρ ≠ 0 := by
    intro h
    have h' := congrArg red (sub_eq_zero.mp h)
    rw [hD,show red ρ = 0 by decide] at h'
    exact one_ne_zero h'
  obtain ⟨k₀,hk₀⟩ := (ram (z-1)).mpr (by rw [map_sub,he.1,map_one,sub_self])
  let m := 2*(v-ρ)*(D-v)*(D-ρ)
  have hm : m ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (by decide : (2:G) ≠ 0) (sub_ne_zero.mpr hv)) h₁) h₂
  obtain ⟨k,p,hk,hp,hpm,hg⟩ := new_prime (k:=k₀) he hn hm
  have hpm' : ∀ x : G, x ∣ m → ¬p ∣ x := fun _ h h' => hpm (h'.trans h)
  have hm₁ : 2*(v-ρ) ∣ m := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have ht := hpm' 2 ((dvd_mul_right _ _).trans hm₁)
  have hrd := hpm' (D-v) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  obtain ⟨t,hk',hg',hh⟩ := precise hp hpm ht hrd hg
  have hw : red (z-t*v) = 1 := by rw [map_sub,he.1,map_mul,he.2.2,mul_zero,sub_zero]
  have hzt : v-ρ ∣ (z-t*v)-1 := by
    have hd : m ∣ t-k₀ := by convert dvd_add hk' hk using 1; ring
    obtain ⟨b,hb⟩ := ((dvd_mul_left (v-ρ) 2).trans hm₁).trans hd
    exact ⟨-k₀-v*b,by linear_combination hk₀-v*hb⟩
  refine ⟨t,never_square hs t,?_,good_values hw he.2.2 hzt⟩
  have hdd : ¬ p ∣ D-ρ*shear z v u t := by
    intro h
    apply hpm' (D-ρ) (dvd_mul_left _ _)
    convert dvd_sub h (dvd_mul_of_dvd_right hg' ρ) using 1
    unfold gap
    ring
  have h4 : ¬ p ∣ (4:G) := by
    rw [show (4:G) = 2*2 by decide]
    exact fun h => ht (or_self_iff.mp (hp.dvd_or_dvd h))
  convert one_factor hp hg' hh (show ¬ p ∣ 4*(D-ρ*shear z v u t) from
    fun h => hdd ((hp.dvd_or_dvd h).resolve_left h4)) using 2
  unfold disc gap shear D Q
  ring

private lemma from_quadratic (hb : QuadraticPrimes) {z u v : G}
    (he : Exceptional z u v) (hs : ¬ IsSquare (Q z u v)) (hv : v ≠ ρ) : Split z u v := by
  obtain ⟨k,hk⟩ := quadratic_exists he hs hv
  obtain ⟨t,ht⟩ := hb _ _ _ hk
  apply quadratic_split (k:=k) (t:=t)
  convert ht using 1
  unfold evalQ
  ring

theorem exceptional_quadratic (hb : QuadraticPrimes) {z u v : G}
    (he : Exceptional z u v) (hs : ¬ IsSquare (Q z u v)) : Split z u v := by
  by_cases hv : v = ρ
  · apply flip
    apply from_quadratic hb
    · exact ⟨he.1,by rw [map_neg,he.2.1,neg_zero],by rw [map_neg,he.2.2,neg_zero]⟩
    · simpa only [Q,neg_mul_neg] using hs
    rw [hv]
    decide
  exact from_quadratic hb he hs hv

theorem via_quadratics (hc : Correlation) (ha : Progression) (hb : QuadraticPrimes) :
    ∀ z u v : G, Split z u v := by
  apply (full_iff hc ha).mpr
  intro z u v he hs
  exact (exceptional_iff he hs).mp (exceptional_quadratic hb he hs)

end GaussianTrace
