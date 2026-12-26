import Mathlib

/-!
Prime-determinant splitting over the Gaussian integers:
simultaneous local admissibility of the fixed ramified first value.
Only explicit elementary shears and finite CRT are used.
-/
namespace GaussianTraceAdmissible

abbrev G := GaussianInt
def rho : G := ⟨1,1⟩
def Q (z u v : G) := z^2+u*v
def red : G →+* ZMod 2 := Zsqrtd.lift ⟨1, by decide⟩

lemma red_sq (a : G) : red (a^2) = red a := by
  rw [map_pow]
  generalize red a = x
  revert x
  decide

lemma ram (a : G) : rho ∣ a ↔ red a = 0 := by
  constructor
  · rintro ⟨x,rfl⟩
    rw [map_mul,show red rho = 0 by decide,zero_mul]
  intro h
  have he : (2:ℤ) ∣ a.re+a.im := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_add]
    change (a.re : ZMod 2) + a.im * 1 = 0 at h
    rwa [mul_one] at h
  obtain ⟨t,ht⟩ := he
  refine ⟨⟨t,a.im-t⟩,?_⟩
  apply Zsqrtd.ext <;> simp [rho,Zsqrtd.re_mul,Zsqrtd.im_mul]; omega

lemma rho_prime : Prime rho := by
  refine ⟨by decide,?_,?_⟩
  · intro h
    have hu := h.map red
    rw [show red rho = 0 by decide] at hu
    exact not_isUnit_zero hu
  · intro a b
    rw [ram,ram,ram,map_mul,mul_eq_zero]
    exact id

def Exceptional (z u v : G) : Prop := red z = 1 ∧ red u = 0 ∧ red v = 0

def wz (s t : G) : G := -t-s*(rho-t^2)
def wu (s t : G) : G := 1-2*s*t-s^2*(rho-t^2)
def wv (_s t : G) : G := rho-t^2
def residual (z u v s t : G) : G := Q (z-wz s t) (u-wu s t) (v-wv s t)

lemma first_value (s t : G) : Q (wz s t) (wu s t) (wv s t) = rho := by
  unfold Q wz wu wv
  ring

lemma residual_identity (z u v s t : G) :
    residual z u v s t = Q z u v + rho - 2*z*wz s t - u*wv s t - v*wu s t := by
  unfold residual Q wz wu wv
  ring

lemma residual_lower (z u v t : G) :
    residual z u v 0 t = Q z u v + rho + 2*z*t-u*(rho-t^2)-v := by
  rw [residual_identity]
  unfold wz wv wu
  ring

lemma residual_upper (z u v s : G) :
    residual z u v s 0 = Q z u v + rho + 2*z*s*rho-u*rho-v*(1-s^2*rho) := by
  rw [residual_identity]
  unfold wz wv wu
  ring

open UniqueFactorizationMonoid

lemma choose_moduli {d : G} (hd : d ≠ 0) (f : Ideal G → G) :
    ∃ t : G, ∀ I : Ideal G, I.IsMaximal → d ∈ I → t - f I ∈ I := by
  classical
  let S := {I : Ideal G // I.IsMaximal ∧ d ∈ I}
  let a : Ideal G := Ideal.span {d}
  have hn : a ≠ 0 := fun h => hd (Ideal.span_singleton_eq_bot.mp h)
  let := fintypeSubtypeDvd a hn
  let : Finite S :=
    Finite.of_injective (fun I : S => (⟨I.val, Ideal.dvd_iff_le.mpr
      ((Ideal.span_singleton_le_iff_mem _).mpr I.2.2)⟩ : {J : Ideal G // J ∣ a}))
       (fun _ _ h => Subtype.ext (congrArg (fun J : {J : Ideal G // J ∣ a} => J.val) h))
  have hp : Pairwise (Function.onFun IsCoprime (fun I : S => I.val)) := by
    intro I J hij
    have := I.property.1
    have := J.property.1
    exact Ideal.isCoprime_of_isMaximal (fun h => hij (Subtype.ext h))
  obtain ⟨t,ht⟩ := Ideal.exists_forall_sub_mem_ideal hp (fun I : S => f I.val)
  exact ⟨t,fun I hi he => ht ⟨I,hi,he⟩⟩

lemma residual_odd {z u v : G} (he : Exceptional z u v) (s t : G) :
    red (residual z u v s t) = 1 := by
  rw [residual_identity]
  obtain ⟨hz,hu,hv⟩ := he
  unfold Q
  simp only [map_add,map_pow,map_mul,map_sub,hz,hu,hv,show red rho=0 by decide,
    show red 2=0 by decide]
  simp


lemma rho_mem_odd {I : Ideal G} (hm : I.IsMaximal) (hi : rho ∈ I) {a : G}
    (ha : red a = 1) : a ∉ I := by
  intro h
  have hd : rho ∣ a-1 := (ram _).mpr (by rw [map_sub,ha,map_one,sub_self])
  have h1 : a-1 ∈ I := I.mem_of_dvd hd hi
  have h2 : (1:G) ∈ I := by convert I.sub_mem h h1 using 1; ring
  exact hm.ne_top ((Ideal.eq_top_iff_one I).mpr h2)

/-- Every maximal ideal admits a point of the same two-shear family.
    At odd primes the five points (0,0),(0,±1),(±1,0) already suffice. -/
lemma local_admissible {z u v : G} (he : Exceptional z u v) (I : Ideal G)
    (hm : I.IsMaximal) : ∃ s t : G, residual z u v s t ∉ I := by
  classical
  let : I.IsMaximal := hm
  by_cases hρ : rho ∈ I
  · exact ⟨0,0,rho_mem_odd hm hρ (residual_odd he 0 0)⟩
  let q := Ideal.Quotient.mk I
  have hram : q rho ≠ 0 := fun h => hρ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have h2 : (2 : G ⧸ I) ≠ 0 := by
    intro h
    apply hram
    apply sq_eq_zero_iff.mp
    rw [← map_pow, show rho^2=2*(⟨0,1⟩:G) by decide,map_mul,map_ofNat,h,zero_mul]
  by_contra! hn
  have h0 : q (residual z u v 0 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hn 0 0)
  have hplus : q (residual z u v 0 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hn 0 1)
  have hminus : q (residual z u v 0 (-1)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hn 0 (-1))
  have hUplus : q (residual z u v 1 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hn 1 0)
  have hUminus : q (residual z u v (-1) 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hn (-1) 0)
  rw [residual_lower] at h0 hplus hminus
  rw [residual_upper] at hUplus hUminus
  simp only [map_add,map_mul,map_sub,map_pow,map_zero,map_one,map_neg,map_ofNat] at h0 hplus hminus hUplus hUminus
  have hu : q u = 0 := by
    apply (mul_eq_zero.mp (show (2 : G ⧸ I)*q u = 0 by
      linear_combination hplus+hminus-2*h0)).resolve_left h2
  have hz : q z = 0 := by
    have hzz : (2 : G ⧸ I)*(2*q z) = 0 := by linear_combination hplus-hminus
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hzz).resolve_left h2)).resolve_left h2
  have hv : q v = 0 := by
    have hvv : (2 : G ⧸ I)*(q rho*q v) = 0 := by
      linear_combination hUplus+hUminus-2*h0
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hvv).resolve_left h2)).resolve_left hram
  unfold Q at h0
  simp only [map_add,map_pow,map_mul,hu,hv,hz] at h0
  apply hram
  linear_combination h0

lemma residual_congr {I : Ideal G} {z u v s t s' t' : G}
    (hs : s-s' ∈ I) (ht : t-t' ∈ I) :
    Ideal.Quotient.mk I (residual z u v s t) =
      Ideal.Quotient.mk I (residual z u v s' t') := by
  let q := Ideal.Quotient.mk I
  have hs' : q s = q s' := sub_eq_zero.mp (by
    rw [←map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hs)
  have ht' : q t = q t' := sub_eq_zero.mp (by
    rw [←map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ht)
  change q _ = q _
  unfold residual Q wz wu wv
  simp only [map_add,map_sub,map_mul,map_pow,map_one,map_neg,map_ofNat,hs',ht']

/-- Simultaneous removal of all local obstructions at primes of any given
    nonzero modulus, without giving up an integral first witness. -/
theorem fixed_first_coprime {z u v : G} (he : Exceptional z u v) {d : G} (hd : d ≠ 0) :
    ∃ x a c : G, Q x a c = rho ∧ IsCoprime d (Q (z-x) (u-a) (v-c)) := by
  classical
  let fs : Ideal G → G := fun I => if hi : I.IsMaximal then
    Classical.choose (local_admissible he I hi) else 0
  let ft : Ideal G → G := fun I => if hi : I.IsMaximal then
    Classical.choose (Classical.choose_spec (local_admissible he I hi)) else 0
  have hf (I : Ideal G) (hi : I.IsMaximal) : residual z u v (fs I) (ft I) ∉ I := by
    simp only [fs,ft,dite_eq_left hi]
    exact Classical.choose_spec (Classical.choose_spec (local_admissible he I hi))
  obtain ⟨s,hs⟩ := choose_moduli hd fs
  obtain ⟨t,ht⟩ := choose_moduli hd ft
  refine ⟨wz s t,wu s t,wv s t,first_value s t,?_⟩
  change IsCoprime d (residual z u v s t)
  rw [← Ideal.isCoprime_span_singleton_iff,Ideal.isCoprime_iff_sup_eq]
  by_contra h
  obtain ⟨I,hi,hle⟩ := Ideal.exists_le_maximal _ h
  have hdI : d ∈ I := (Ideal.span_singleton_le_iff_mem _).mp (sup_le_iff.mp hle).1
  have hrI : residual z u v s t ∈ I :=
    (Ideal.span_singleton_le_iff_mem _).mp (sup_le_iff.mp hle).2
  apply hf I hi
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← residual_congr (hs I hi hdI) (ht I hi hdI)]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hrI

#print axioms fixed_first_coprime
end GaussianTraceAdmissible
