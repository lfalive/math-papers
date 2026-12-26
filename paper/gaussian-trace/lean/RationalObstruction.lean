import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Algebra
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
A genuine rational-function obstruction to constructing a fixed-first
prime-determinant family by affine-linear second values.  Polynomial
coordinate families were handled by the earlier even-degree theorem.
Here all coordinates may be rational functions.
-/
namespace GaussianTraceRationalObstruction
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

noncomputable def f (D r : K) : K[X] := X^2-C (D*r)
omit [CharZero K] in
lemma fdeg (D r : K) : (f D r).natDegree=2 := by
  unfold f
  exact natDegree_X_pow_sub_C _
omit [CharZero K] in
lemma firr {D r : K} (hDr : ¬IsSquare (D*r)) : Irreducible (f D r) := by
  unfold f
  apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
  intro b hb
  exact hDr ⟨b,by rw [←hb,pow_two]⟩

/-- D remains nonsquare modulo X²-Dr when D and r are both nonsquares.
This is the residue-field lemma that supplies an inert valuation at F. -/
lemma no_square_mod {D r : K} (hD : ¬IsSquare D) (hr : ¬IsSquare r)
    (_hDr : ¬IsSquare (D*r)) (p : K[X]) :
    ¬ f D r ∣ p^2-C D := by
  intro hp
  let F := f D r
  have hm : F.Monic := monic_X_pow_sub_C _ (by decide)
  have hfdeg : F.natDegree=2 := fdeg D r
  have hf1 : F≠1 := by
    intro h
    rw [h,natDegree_one] at hfdeg
    omega
  have hd := natDegree_modByMonic_lt p hm hf1
  rw [hfdeg] at hd
  obtain ⟨b,a,hrem⟩ := exists_eq_X_add_C_of_natDegree_le_one (by omega :
    (p %ₘ F).natDegree ≤ 1)
  have hmod : F ∣ C b*X+C a-p := by
    rw [←hrem]
    exact dvd_modByMonic_sub p F
  obtain ⟨k,hk⟩ := hmod
  obtain ⟨q,hq⟩ := hp
  have hdiv : F ∣ (C b*X+C a)^2-C D := by
    refine ⟨q+k*(C b*X+C a+p),?_⟩
    linear_combination hq+(C b*X+C a+p)*hk
  let L : K[X] := C (a^2+b^2*(D*r)-D)+C (2*a*b)*X
  have hrem2 : (C b*X+C a)^2-C D=C (b^2)*F+L := by
    dsimp [F,f,L]
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
    ring
  have hdivL : F ∣ L := by
    rw [hrem2] at hdiv
    exact (dvd_add_right (dvd_mul_left F (C (b^2)))).mp hdiv
  have hLdeg : L.natDegree ≤ 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    simp only [L,coeff_add,coeff_C_mul,coeff_C,coeff_X,
      ite_eq_right (show n≠0 by omega),ite_eq_right (show 1≠n by omega),mul_zero,add_zero]
  have hL : L=0 := by
    by_contra hne
    exact (hm.not_dvd_of_natDegree_lt hne (by rw [hfdeg]; omega)) hdivL
  have h0 : a^2+b^2*(D*r)-D=0 := by
    have h := congrArg (fun p : K[X] => p.coeff 0) hL
    simpa only [L,coeff_add,coeff_C,coeff_C_mul,coeff_X,coeff_zero,ite_true,
      ite_eq_right (by decide : (1:ℕ)≠0),mul_zero,add_zero] using h
  have h1 : 2*a*b=0 := by
    have h := congrArg (fun p : K[X] => p.coeff 1) hL
    simpa only [L,coeff_add,coeff_C,coeff_C_mul,coeff_X,coeff_zero,
      ite_eq_right (by decide : (1:ℕ)≠0),ite_true,mul_one,zero_add] using h
  have hab : a*b=0 := by
    have h : (2:K)*(a*b)=0 := by linear_combination h1
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  rcases mul_eq_zero.mp hab with ha|hb
  · have hDn : D≠0 := fun h => hD ⟨0,by simp [h]⟩
    have hb2 : b^2*r=1 := by
      apply mul_left_cancel₀ hDn
      rw [ha] at h0
      linear_combination h0
    have hbn : b≠0 := by
      intro hb
      simp [hb] at hb2
    apply hr
    refine ⟨b⁻¹,?_⟩
    field_simp
    linear_combination hb2
  · apply hD
    exact ⟨a,by rw [hb] at h0; linear_combination -h0⟩

lemma norm_vanish {D r : K} (hD : ¬IsSquare D) (hr : ¬IsSquare r)
    (hDr : ¬IsSquare (D*r)) {y w : K[X]} (h : f D r ∣ y^2-C D*w^2) :
    f D r ∣ y ∧ f D r ∣ w := by
  have hp : Prime (f D r) := (irreducible_iff_prime.mp (firr hDr))
  have hw : f D r ∣ w := by
    by_contra hnd
    obtain ⟨s,t,he⟩ := hp.coprime_iff_not_dvd.mpr hnd
    obtain ⟨k,hk⟩ := h
    apply no_square_mod hD hr hDr (t*y)
    refine ⟨t^2*k-s*(1+t*w)*C D,?_⟩
    linear_combination t^2*hk+C D*(1+t*w)*he
  refine ⟨hp.dvd_of_dvd_pow (n:=2) ?_,hw⟩
  have hh := dvd_add h (dvd_mul_of_dvd_right (dvd_pow hw (by decide : 2 ≠ 0)) (C D))
  simpa only [sub_add_cancel] using hh

/-- A quadratic inert prime cannot occur with odd valuation in a norm,
even after multiplying by an arbitrary polynomial square. -/
theorem no_polynomial_norm {D r : K} (hD : ¬IsSquare D) (hr : ¬IsSquare r)
    (hDr : ¬IsSquare (D*r)) (y w q : K[X]) (hq : q≠0) :
    y^2-C D*w^2 ≠ f D r*q^2 := by
  let F := f D r
  have hp : Prime F := irreducible_iff_prime.mp (firr hDr)
  have hF : F≠0 := hp.ne_zero
  have hdeg : F.natDegree=2 := fdeg D r
  suffices H : ∀ n : ℕ, ∀ (a b c : K[X]), c.natDegree=n → c≠0 →
    a^2-C D*b^2=F*c^2 → False by
    exact fun h => H q.natDegree y w q rfl hq h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b c hn hc heq
    have hdiv : F ∣ a^2-C D*b^2 := ⟨c^2,heq⟩
    obtain ⟨⟨a',ha'⟩,⟨b',hb'⟩⟩ := norm_vanish hD hr hDr hdiv
    rw [ha',hb'] at heq
    have heq' : F*(a'^2-C D*b'^2)=c^2 := by
      apply mul_left_cancel₀ hF
      linear_combination heq
    obtain ⟨c',hc'⟩ := hp.dvd_of_dvd_pow (n:=2) (show F ∣ c^2 from ⟨_,heq'.symm⟩)
    have hc'' : c'≠0 := fun h => hc (by rw [hc',h,mul_zero])
    have heq'' : a'^2-C D*b'^2=F*c'^2 := by
      apply mul_left_cancel₀ hF
      rw [hc'] at heq'
      linear_combination heq'
    have hlt : c'.natDegree<n := by
      rw [hc',natDegree_mul hF hc'',hdeg] at hn
      omega
    exact ih _ hlt a' b' c' rfl hc'' heq''

/-- No rational norm representation of the canonical parameter. -/
theorem no_rational_norm {D r : K} (hD : ¬IsSquare D) (hr : ¬IsSquare r)
    (hDr : ¬IsSquare (D*r)) (y w : FractionRing K[X]) :
    y^2-algebraMap K[X] (FractionRing K[X]) (C D)*w^2 ≠
      algebraMap K[X] (FractionRing K[X]) (f D r) := by
  intro h
  let j := algebraMap K[X] (FractionRing K[X])
  obtain ⟨a,b,hb,hy⟩ := IsFractionRing.div_surjective K[X] y
  obtain ⟨c,d,hd,hw⟩ := IsFractionRing.div_surjective K[X] w
  have hb0 : b≠0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hd0 : d≠0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hj : Function.Injective j := IsFractionRing.injective _ _
  have hb1 : j b≠0 := fun h => hb0 (hj (h.trans (map_zero j).symm))
  have hd1 : j d≠0 := fun h => hd0 (hj (h.trans (map_zero j).symm))
  apply no_polynomial_norm hD hr hDr (a*d) (c*b) (b*d) (mul_ne_zero hb0 hd0)
  apply hj
  simp only [map_sub,map_mul,map_pow]
  change j a/j b=y at hy
  change j c/j d=w at hw
  have he : (j a*j d)^2-j (C D)*(j c*j b)^2 =
      (j b*j d)^2*(y^2-j (C D)*w^2) := by
    rw [←hy,←hw]
    field_simp
  rw [he]
  change y^2-j (C D)*w^2=j (f D r) at h
  rw [h,mul_comm]

#print axioms no_rational_norm

/-- Exact matrix specialization over the rational-function field.  The
normalized second value D+r-2X is equivalent, by an invertible affine
change of variable, to an arbitrary nonconstant affine-linear value. -/
theorem no_rational_matrix_section {z u v r : K}
    (hD : ¬IsSquare (z^2+u*v)) (hr : ¬IsSquare r)
    (hDr : ¬IsSquare ((z^2+u*v)*r))
    (x a c : FractionRing K[X]) :
    ¬ (x^2+a*c=algebraMap K[X] (FractionRing K[X]) (C r) ∧
      (algebraMap K[X] (FractionRing K[X]) (C z)-x)^2+
       (algebraMap K[X] (FractionRing K[X]) (C u)-a)*
       (algebraMap K[X] (FractionRing K[X]) (C v)-c)=
       algebraMap K[X] (FractionRing K[X]) (C (z^2+u*v+r)-2*X)) := by
  rintro ⟨hQ,hres⟩
  let j := algebraMap K[X] (FractionRing K[X])
  let D := z^2+u*v
  let Z := j (C z)
  let U := j (C u)
  let V := j (C v)
  let R := j (C r)
  let d := j (C D)
  let T := j X
  have hd : d=Z^2+U*V := by
    simp only [d,D,Z,U,V,map_add,map_pow,map_mul]
  have hU0 : u≠0 := by
    intro h
    apply hD
    exact ⟨z,by simp [h,pow_two]⟩
  have hU : U≠0 := by
    intro e
    apply hU0
    have hh : C u=0 := (IsFractionRing.injective K[X] (FractionRing K[X])) (e.trans (map_zero j).symm)
    exact C_eq_zero.mp hh
  change x^2+a*c=R at hQ
  have hpola : 2*Z*x+U*c+V*a=2*T := by
    have he : (Z-x)^2+(U-a)*(V-c)=d+R-2*T := by
      convert hres using 1
      simp only [D,d,R,T,map_sub,map_add,map_mul,map_ofNat]
      rfl
    linear_combination hQ-he-hd
  have hnorm : (d*a/U-T)^2-d*(x-Z*a/U)^2=T^2-d*R := by
    calc
      _ = T^2-d*x^2+d*(a/U)*(V*a-2*T+2*Z*x) := by
        field_simp [hU]
        linear_combination d*a^2*hd
      _ = T^2-d*R := by
        rw [show V*a-2*T+2*Z*x=-U*c by linear_combination hpola]
        have hprod : d*(a/U)*(-U*c) = -d*a*c := by field_simp [hU]
        rw [hprod]
        linear_combination -d*hQ
  apply no_rational_norm (D:=D) (r:=r) hD hr hDr (d*a/U-T) (x-Z*a/U)
  change (d*a/U-T)^2-d*(x-Z*a/U)^2=j (f D r)
  rw [hnorm]
  simp only [f,d,R,T,map_sub,map_mul,map_pow]

#print axioms no_rational_matrix_section


abbrev G := GaussianInt
abbrev K0 := FractionRing G
abbrev RF := FractionRing K0[X]

lemma gaussian_nonsquare_frac {d : G} (hd : ¬IsSquare d) :
    ¬IsSquare (algebraMap G K0 d) := by
  rintro ⟨w,hw⟩
  have hsq : w^2=algebraMap G K0 d := by rw [pow_two,←hw]
  have hi : IsIntegral G w := by
    refine ⟨X^2-C d,monic_X_pow_sub_C d (by decide),?_⟩
    simp [hsq]
  obtain ⟨y,hy⟩ := (isIntegrallyClosed_iff K0).mp (inferInstance : IsIntegrallyClosed G) hi
  apply hd
  refine ⟨y,?_⟩
  apply IsFractionRing.injective G K0
  rw [map_mul,hy,←hw]

lemma prime_product_nonsquare {D r : G} (hp : Prime r) (hnd : ¬r ∣ D) :
    ¬ IsSquare (D*r) := by
  rintro ⟨w,hw⟩
  have hf : r∣w*w := hw ▸ dvd_mul_left r D
  obtain ⟨k,hk⟩ := (hp.dvd_or_dvd hf).elim id id
  have hh : r*D=r*(r*k^2) := by
    rw [mul_comm r D,hw,hk]
    ring
  exact hnd ⟨k^2,mul_left_cancel₀ hp.ne_zero hh⟩

/-- Actual Gaussian-int target: the exceptional class implies rho does not
divide D; the forced ramified prime therefore satisfies the hypotheses. -/
theorem gaussian_prime_no_rational_matrix_section (z u v r : G)
    (hD : ¬IsSquare (z^2+u*v)) (hp : Prime r) (hnd : ¬r ∣ z^2+u*v)
    (x a c : RF) :
    let m := algebraMap G K0
    let j := algebraMap K0[X] RF
    ¬ (x^2+a*c=j (C (m r)) ∧
      (j (C (m z))-x)^2+(j (C (m u))-a)*(j (C (m v))-c)=
        j (C (m (z^2+u*v+r))-2*X)) := by
  dsimp only
  let m := algebraMap G K0
  have hr : ¬IsSquare r := by
    rintro ⟨w,hw⟩
    have h := hp.irreducible.isUnit_or_isUnit hw
    exact hp.not_isUnit (hw ▸ h.elim (fun h => h.mul h) (fun h => h.mul h))
  have hD' : ¬IsSquare ((m z)^2+m u*m v) := by
    rw [←map_pow,←map_mul,←map_add]
    exact gaussian_nonsquare_frac hD
  have hr' : ¬IsSquare (m r) := gaussian_nonsquare_frac hr
  have hDr' : ¬IsSquare (((m z)^2+m u*m v)*m r) := by
    rw [←map_pow,←map_mul,←map_add,←map_mul]
    exact gaussian_nonsquare_frac (prime_product_nonsquare hp hnd)
  simpa only [m,map_add,map_mul,map_pow] using
    no_rational_matrix_section hD' hr' hDr' x a c

#print axioms gaussian_prime_no_rational_matrix_section

end GaussianTraceRationalObstruction
