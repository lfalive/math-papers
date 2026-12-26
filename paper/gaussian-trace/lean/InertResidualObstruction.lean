import Mathlib

namespace GaussianTraceInertResidual

theorem residual_norm_identity {R : Type*} [CommRing R]
    (z u v x a c r q : R)
    (hr : x^2+a*c=r) (hq : (z-x)^2+(u-a)*(v-c)=q) :
    let D := z^2+u*v
    let C := D+r-q
    (2*D*a-u*C)^2 - 4*D*(u*x-z*a)^2 = u^2*(C^2-4*D*r) := by
  dsimp only
  have hC : z^2+u*v+r-q=2*z*x+u*c+v*a := by linear_combination hq-hr
  rw [hC, ← hr]
  ring

/-- An inert residue class forces both norm coordinates to vanish. -/
theorem norm_zero_inert {R : Type*} [CommRing R] (I : Ideal R)
    (hI : I.IsMaximal) (D X Y : R)
    (hns : ¬ IsSquare (Ideal.Quotient.mk I D))
    (hN : X^2-D*Y^2 ∈ I) :
    X ∈ I ∧ Y ∈ I := by
  classical
  let := hI
  let : Field (R ⧸ I) := Ideal.Quotient.field I
  let m := Ideal.Quotient.mk I
  have he : (m X)^2 - m D*(m Y)^2=0 := by
    simpa only [map_sub,map_mul,map_pow] using (Ideal.Quotient.eq_zero_iff_mem.mpr hN)
  have hY : m Y=0 := by
    by_contra hn
    apply hns
    refine ⟨m X / m Y, ?_⟩
    field_simp
    linear_combination -he
  have hX : m X=0 := by
    rw [hY,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero] at he
    exact sq_eq_zero_iff.mp he
  exact ⟨Ideal.Quotient.eq_zero_iff_mem.mp hX,Ideal.Quotient.eq_zero_iff_mem.mp hY⟩

/-- Cancellation of a coprime square factor over a commutative ring,
using an explicit cubic Bezout identity rather than unique factorization. -/
theorem square_coprime_cancel {R : Type*} [CommRing R] {p u f : R}
    (hcop : IsCoprime p u) (hdiv : p^2 ∣ u^2*f) : p^2 ∣ f := by
  obtain ⟨A,B,hAB⟩ := hcop
  obtain ⟨k,hk⟩ := hdiv
  let X := A^2*(A*p+3*B*u)
  let Y := B^2*(B*u+3*A*p)
  have h : X*p^2+Y*u^2=1 := by
    calc
      _ = (A*p+B*u)^3 := by dsimp [X,Y]; ring
      _ = 1 := by rw [hAB]; norm_num
  refine ⟨X*f+Y*k,?_⟩
  calc
    f = (X*p^2+Y*u^2)*f := by rw [h,one_mul]
    _ = X*(p^2*f)+Y*(u^2*f) := by ring
    _ = _ := by rw [hk]; ring

/-- If a prime of the ground ring is inert in the quadratic extension
determined by D, then every representable residual value q has even
divisibility at least at the first occurrence of the discriminant.
This applies to arbitrary integral coordinates, not parameterized families. -/
theorem residual_prime_square_obstruction {R : Type*} [CommRing R]
    (z u v x a c r q p : R)
    (hr : x^2+a*c=r) (hq : (z-x)^2+(u-a)*(v-c)=q)
    (hmax : (Ideal.span ({p}:Set R)).IsMaximal)
    (hns : ¬ IsSquare (Ideal.Quotient.mk (Ideal.span ({p}:Set R)) (z^2+u*v)))
    (hcop : IsCoprime p u)
    (hp : p ∣ (z^2+u*v+r-q)^2-4*(z^2+u*v)*r) :
    p^2 ∣ (z^2+u*v+r-q)^2-4*(z^2+u*v)*r := by
  let D := z^2+u*v
  let C := D+r-q
  let X := 2*D*a-u*C
  let Y := 2*(u*x-z*a)
  let F := C^2-4*D*r
  have he : X^2-D*Y^2=u^2*F := by
    have h := residual_norm_identity z u v x a c r q hr hq
    dsimp [X,Y,F,D,C]
    dsimp only at h
    linear_combination h
  have hmem : X^2-D*Y^2 ∈ Ideal.span ({p}:Set R) := by
    rw [he,Ideal.mem_span_singleton]
    exact dvd_mul_of_dvd_right hp _
  obtain ⟨hX,hY⟩ := norm_zero_inert (Ideal.span ({p}:Set R)) hmax D X Y hns hmem
  rw [Ideal.mem_span_singleton] at hX hY
  obtain ⟨X',hX'⟩:=hX
  obtain ⟨Y',hY'⟩:=hY
  apply square_coprime_cancel hcop
  refine ⟨X'^2-D*Y'^2,?_⟩
  rw [←he,hX',hY']
  ring

#print axioms residual_norm_identity
#print axioms residual_prime_square_obstruction
end GaussianTraceInertResidual
namespace GaussianTraceInertResidual
abbrev G := GaussianInt

def D0 : G := ⟨1,2⟩
def rho0 : G := ⟨1,1⟩
def q0 : G := ⟨2,2⟩
def I3 : Ideal G := Ideal.span ({3}:Set G)

lemma prime_three_gaussian : Prime (3:G) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 3 (by decide)

lemma max_I3 : I3.IsMaximal := by
  have hp := prime_three_gaussian
  apply ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isMaximal
  simp [hp.ne_zero]

lemma D0_nonsquare_mod3 : ¬ IsSquare (Ideal.Quotient.mk I3 D0) := by
  rintro ⟨t,ht⟩
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective (I:=I3) t
  have hd : (3:G) ∣ D0-w*w := by
    apply Ideal.mem_span_singleton.mp
    change D0-w*w∈I3
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,map_mul,ht,sub_self]
  obtain ⟨ha,hb⟩ := (Zsqrtd.intCast_dvd 3 (D0-w*w)).mp hd
  have ha' : (3:ℤ) ∣ 1-(w.re*w.re-w.im*w.im) := by
    simpa [D0,sub_eq_add_neg] using ha
  have hb' : (3:ℤ) ∣ 2-(w.re*w.im+w.im*w.re) := by
    simpa [D0] using hb
  have hae := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr ha'
  have hbe := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hb'
  push_cast at hae hbe
  exact (show ∀ a b:ZMod 3, 1-(a*a-b*b)=0 → 2-(a*b+b*a)=0 → False by decide) _ _ hae hbe

lemma coprime_three_rho : IsCoprime (3:G) rho0 := by
  refine ⟨1,⟨-1,1⟩,?_⟩
  decide

/-- An entire congruence class of possible residual primes is excluded
for the genuinely nonsquare exceptional target (1,1+i,1+i) if the
first value is 1+i. This is stronger than a finite scan: the assertion
holds for every Gaussian integer q in the indicated class, regardless
of the size of q or the choice of the integral witness. -/
theorem explicit_progression_excluded (q : G) (hq : (9:G) ∣ q-q0) :
    ¬ ∃ x a c : G, x^2+a*c=rho0 ∧
      ((1:G)-x)^2+(rho0-a)*(rho0-c)=q := by
  rintro ⟨x,a,c,hr,hq'⟩
  obtain ⟨k,hk⟩ := hq
  have hQ : q=q0+(9:G)*k := by linear_combination hk
  have hD : (1:G)^2+rho0*rho0=D0 := by decide
  let F := (D0+rho0-q)^2-4*D0*rho0
  let T := (9:G)*k^2-2*(D0+rho0-q0)*k
  have hbase : (D0+rho0-q0)^2-4*D0*rho0=(⟨3,-12⟩:G) := by decide
  have hF : F=(⟨3,-12⟩:G)+(9:G)*T := by
    unfold F T
    rw [hQ,←hbase]
    ring
  have h3 : (3:G) ∣ F := by
    refine ⟨(⟨1,-4⟩:G)+(3:G)*T,?_⟩
    rw [hF]
    have he : (⟨3,-12⟩:G)=(3:G)*(⟨1,-4⟩:G) := by decide
    rw [he]
    ring
  have hns : ¬ IsSquare (Ideal.Quotient.mk (Ideal.span ({(3:G)}:Set G)) ((1:G)^2+rho0*rho0)) := by
    rw [hD]
    exact D0_nonsquare_mod3
  have hp : (3:G) ∣ ((1:G)^2+rho0*rho0+rho0-q)^2-4*((1:G)^2+rho0*rho0)*rho0 := by
    rw [hD]
    exact h3
  have hh := residual_prime_square_obstruction (1:G) rho0 rho0 x a c rho0 q (3:G)
    hr hq' max_I3 hns coprime_three_rho hp
  rw [hD] at hh
  have h9 : (9:G) ∣ F := by
    change (3:G)^2 ∣ F at hh
    norm_num at hh ⊢
    exact hh
  have hbad : (9:G) ∣ (⟨3,-12⟩:G) := by
    have he : (⟨3,-12⟩:G)=F-(9:G)*T := by rw [hF]; ring
    rw [he]
    exact dvd_sub h9 (dvd_mul_right _ _)
  have hz := (Zsqrtd.intCast_dvd 9 (⟨3,-12⟩:G)).mp hbad
  norm_num at hz

#print axioms explicit_progression_excluded
end GaussianTraceInertResidual
