import Mathlib

/-!
An obstruction to a frequently attempted route: a polynomial family with
a fixed nonsquare determinant cannot produce a nonconstant arithmetic
progression of second determinants if the target determinant is nonsquare.
The assertion is valid over any field.
-/
namespace GaussianTraceNoLinear
open Polynomial

variable {K : Type*} [Field K]

/-- A nonzero isotropic vector orthogonal to (z,u,v) forces z²+uv to be
a square.  This is an elementary form of the anisotropy condition behind the
Pell reduction. -/
lemma orthogonal_isotropic_zero {z u v x a c : K}
    (hD : ¬ IsSquare (z^2+u*v))
    (hQ : x^2+a*c=0) (hL : 2*z*x+u*c+v*a=0) :
    x=0 ∧ a=0 ∧ c=0 := by
  have hu : u ≠ 0 := by
    intro h
    apply hD
    exact ⟨z,by simp [h,pow_two]⟩
  by_cases ha : a = 0
  · have hx : x=0 := by
      apply sq_eq_zero_iff.mp
      simpa [ha] using hQ
    have hc : c=0 := by
      have h : u*c=0 := by simpa [hx,ha] using hL
      exact (mul_eq_zero.mp h).resolve_left hu
    exact ⟨hx,ha,hc⟩
  · exfalso
    apply hD
    have hn : (u*x-z*a)^2=(z^2+u*v)*a^2 := by
      linear_combination u^2*hQ-u*a*hL
    refine ⟨(u*x-z*a)/a,?_⟩
    field_simp
    linear_combination -hn

lemma coeff_product_top {p q : K[X]} {k : ℕ}
    (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k) :
    (p*q).coeff (k+k) = p.coeff k * q.coeff k := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_single (k,k) ?_ ?_
  · intro ij hij hne
    have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases h : k < ij.1
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h),zero_mul]
    · have h' : k < ij.2 := by
        by_contra! h'
        apply hne
        exact Prod.ext (by omega) (by omega)
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h'),mul_zero]
  · intro hn
    exact (hn (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim

lemma coeff_product_zero (p q : K[X]) :
    (p*q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  rw [coeff_mul,Finset.Nat.antidiagonal_zero,Finset.sum_singleton]

lemma deg_lt_of_coeff_zero {p : K[X]} {k : ℕ} (hk : 0<k)
    (hdeg : p.natDegree ≤ k) (h : p.coeff k=0) : p.natDegree < k := by
  by_contra! hh
  have he : p.natDegree=k := le_antisymm hdeg hh
  have hn : p≠0 := by
    intro hz
    rw [hz,natDegree_zero] at he
    omega
  have h' : p.leadingCoeff=0 := by rw [← coeff_natDegree,he,h]
  exact (leadingCoeff_ne_zero.mpr hn) h'

/-- An irreducible divisor of x(T)^2-r has even degree, since its root
field contains a root of the nonsquare quadratic X²-r. -/
lemma irreducible_divisor_even {r : K} (hr : ¬ IsSquare r)
    {p x : K[X]} (hp : Irreducible p) (hd : p ∣ x^2-C r) :
    2 ∣ p.natDegree := by
  let : Fact (Irreducible p) := ⟨hp⟩
  let w : AdjoinRoot p := AdjoinRoot.mk p x
  have hroot : w^2 = algebraMap K (AdjoinRoot p) r := by
    have h := (AdjoinRoot.mk_eq_zero (f:=p)).mpr hd
    dsimp [w]
    rw [map_sub,map_pow,AdjoinRoot.mk_C,sub_eq_zero] at h
    exact h
  have hquad : Irreducible (X^2-C r) := by
    apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
    intro b hb
    exact hr ⟨b,by rw [←hb,pow_two]⟩
  have haeval : aeval w (X^2-C r) = 0 := by simp [hroot]
  have hm : X^2-C r = minpoly K w :=
    minpoly.eq_of_irreducible_of_monic hquad haeval (monic_X_pow_sub_C r (by decide))
  have hi : IsIntegral K w := ⟨X^2-C r, monic_X_pow_sub_C r (by decide), haeval⟩
  have h := minpoly.degree_dvd (L:=AdjoinRoot p) hi
  rw [←hm,natDegree_X_pow_sub_C] at h
  change 2 ∣ Module.finrank K (K[X] ⧸ Ideal.span {p}) at h
  rwa [finrank_quotient_span_eq_natDegree] at h

/-- Every divisor (not only an irreducible one) has even degree. -/
lemma divisor_even {r : K} (hr : ¬ IsSquare r) {p x : K[X]} (hd : p ∣ x^2-C r) :
    2 ∣ p.natDegree := by
  refine WfDvdMonoid.induction_on_irreducible
    (motive:=fun q : K[X] => q ∣ x^2-C r → 2 ∣ q.natDegree) p ?_ ?_ ?_ hd
  · intro _
    simp
  · intro q hq _
    rw [natDegree_eq_zero_of_isUnit hq]
    simp
  · intro a i ha hi ih h
    have hia : i≠0 := hi.ne_zero
    rw [natDegree_mul hia ha]
    exact dvd_add (irreducible_divisor_even hr hi ((dvd_mul_right i a).trans h))
      (ih ((dvd_mul_left a i).trans h))

lemma fixed_nonsquare_max_even {r : K} {x a c : K[X]} (hr : ¬ IsSquare r)
    (hQ : x^2+a*c=C r) :
    2 ∣ max x.natDegree (max a.natDegree c.natDegree) := by
  have hne : a*c ≠ 0 := by
    intro h
    rw [h,add_zero] at hQ
    apply hr
    refine ⟨x.coeff 0,?_⟩
    have he := congrArg (fun q : K[X] => q.coeff 0) hQ
    simpa [pow_two,coeff_product_zero,coeff_C] using he.symm
  have ha : a≠0 := fun h => hne (by rw [h,zero_mul])
  have hc : c≠0 := fun h => hne (by rw [h,mul_zero])
  have hEq : x^2-C r = -(a*c) := by linear_combination hQ
  have had : a ∣ x^2-C r := by
    rw [hEq]
    exact dvd_neg.mpr (dvd_mul_right a c)
  have hcd : c ∣ x^2-C r := by
    rw [hEq]
    exact dvd_neg.mpr (dvd_mul_left c a)
  have heA := divisor_even hr had
  have heC := divisor_even hr hcd
  have hmax : x.natDegree ≤ max a.natDegree c.natDegree := by
    by_cases hx : x.natDegree=0
    · simp [hx]
    have hxpos : 0<x.natDegree := by omega
    have hxne : x≠0 := by
      intro h
      simp [h] at hx
    have hDeg : (x^2).natDegree = 2*x.natDegree := by
      rw [natDegree_pow]
    have hlt : (C r).natDegree < (x^2).natDegree := by
      rw [natDegree_C,hDeg]
      omega
    have h1 := natDegree_sub_eq_left_of_natDegree_lt hlt
    rw [hEq,natDegree_neg,natDegree_mul ha hc,hDeg] at h1
    omega
  rw [max_eq_right hmax]
  rcases le_total a.natDegree c.natDegree with h | h
  · simpa [max_eq_right h] using heC
  · simpa [max_eq_left h] using heA

/-- The exact degree of the residual equals the largest coordinate degree:
a leading cancellation would give a nonzero isotropic vector
orthogonal to the nonsquare target. -/
theorem residual_degree_eq {z u v r : K} {x a c : K[X]}
    (hD : ¬ IsSquare (z^2+u*v)) (hQ : x^2+a*c=C r) :
    ((C z-x)^2+(C u-a)*(C v-c)).natDegree =
      max x.natDegree (max a.natDegree c.natDegree) := by
  let P := (C z-x)^2+(C u-a)*(C v-c)
  let k := max x.natDegree (max a.natDegree c.natDegree)
  have hxk : x.natDegree ≤ k := le_max_left _ _
  have hak : a.natDegree ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hck : c.natDegree ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  have hpola : P = C (z^2+u*v+r) - C (2*z)*x-C u*c-C v*a := by
    dsimp [P]
    simp only [map_add,map_mul,map_ofNat,map_pow]
    linear_combination hQ
  have hle : P.natDegree ≤ k := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [hpola]
    simp only [coeff_sub,coeff_C_mul,coeff_C,ite_eq_right (show n≠0 by omega),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hxk hn),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hak hn),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hck hn),mul_zero,sub_zero]
  change P.natDegree=k
  apply le_antisymm hle
  by_contra! hlt
  have hk : 0<k := Nat.zero_lt_of_lt hlt
  have hQk : (x.coeff k)^2+a.coeff k*c.coeff k = 0 := by
    have hh := congrArg (fun p : K[X] => p.coeff (k+k)) hQ
    simpa only [pow_two,coeff_add,coeff_product_top hxk hxk,coeff_product_top hak hck,
      coeff_C,ite_eq_right (show k+k≠0 by omega)] using hh
  have hLk : 2*z*x.coeff k+u*c.coeff k+v*a.coeff k = 0 := by
    have hh := congrArg (fun p : K[X] => p.coeff k) hpola
    simp only [coeff_sub,coeff_C_mul,coeff_C,ite_eq_right (show k≠0 by omega),
      coeff_eq_zero_of_natDegree_lt hlt] at hh
    linear_combination hh
  obtain ⟨h₁,h₂,h₃⟩ := orthogonal_isotropic_zero hD hQk hLk
  have hxlt := deg_lt_of_coeff_zero hk hxk h₁
  have halt := deg_lt_of_coeff_zero hk hak h₂
  have hclt := deg_lt_of_coeff_zero hk hck h₃
  dsimp [k] at *
  omega

/-- Strong form of no-linear: every polynomial residual is of even
degree, including a constant. -/
theorem residual_degree_even {z u v r : K} {x a c : K[X]}
    (hD : ¬ IsSquare (z^2+u*v)) (hr : ¬ IsSquare r) (hQ : x^2+a*c=C r) :
    2 ∣ ((C z-x)^2+(C u-a)*(C v-c)).natDegree := by
  rw [residual_degree_eq hD hQ]
  exact fixed_nonsquare_max_even hr hQ

#print axioms residual_degree_even


/-- Specialization to the actual Gaussian-integer problem. A nonsquare
Gaussian integer is still nonsquare in its fraction field. -/
lemma gaussian_nonsquare_frac {d : GaussianInt} (hd : ¬ IsSquare d) :
    ¬ IsSquare (algebraMap GaussianInt (FractionRing GaussianInt) d) := by
  rintro ⟨w,hw⟩
  have hsq : w^2 = algebraMap GaussianInt (FractionRing GaussianInt) d := by
    rw [pow_two,←hw]
  have hi : IsIntegral GaussianInt w := by
    refine ⟨X^2-C d,monic_X_pow_sub_C d (by decide),?_⟩
    simp [hsq]
  obtain ⟨y,hy⟩ := (isIntegrallyClosed_iff (FractionRing GaussianInt)).mp
    (inferInstance : IsIntegrallyClosed GaussianInt) hi
  apply hd
  refine ⟨y,?_⟩
  apply IsFractionRing.injective GaussianInt (FractionRing GaussianInt)
  rw [map_mul,hy,←hw]

theorem gaussian_fixed_prime_residual_even (z u v r : GaussianInt)
    (hD : ¬ IsSquare (z^2+u*v)) (hr : Prime r) {x a c : GaussianInt[X]}
    (hQ : x^2+a*c=C r) :
    2 ∣ ((C z-x)^2+(C u-a)*(C v-c)).natDegree := by
  let f := algebraMap GaussianInt (FractionRing GaussianInt)
  have hrs : ¬ IsSquare r := by
    rintro ⟨w,hw⟩
    have h := hr.irreducible.isUnit_or_isUnit hw
    exact hr.not_isUnit (hw ▸ h.elim (fun h => h.mul h) (fun h => h.mul h))
  have hD' : ¬ IsSquare (f z^2+f u*f v) := by
    rw [←map_pow,←map_mul,←map_add]
    exact gaussian_nonsquare_frac hD
  have hr' : ¬ IsSquare (f r) := gaussian_nonsquare_frac hrs
  have hQ' : (x.map f)^2+a.map f*c.map f=C (f r) := by
    have h := congrArg (Polynomial.map f) hQ
    simpa using h
  have h := residual_degree_even hD' hr' hQ'
  have hi : Function.Injective f := IsFractionRing.injective _ _
  have he : ((C z-x)^2+(C u-a)*(C v-c)).map f =
    (C (f z)-x.map f)^2+(C (f u)-a.map f)*(C (f v)-c.map f) := by simp
  rw [←he,natDegree_map_eq_of_injective hi] at h
  exact h

#print axioms gaussian_fixed_prime_residual_even

end GaussianTraceNoLinear
