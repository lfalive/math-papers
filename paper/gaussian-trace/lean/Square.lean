import Reduction

/-! The exceptional scalar class with square negative determinant.
Only the final prime-in-progression step uses an analytic hypothesis. -/
namespace GaussianTrace
open UniqueFactorizationMonoid

def Progression : Prop :=
  ∀ h l : G, l ≠ 0 → IsCoprime l h → ∃ w : G, Prime (h-l*w)

def run (z v t : G) := z^2+ρ-2*z*t-(ρ-t^2)*v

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

lemma parity_mod {I : Ideal G} (hi : ρ ∈ I) {z : G} (hz : red z = 1) :
    Ideal.Quotient.mk I z = 1 := by
  have h : ρ ∣ z-1 := (ram _).mpr (by rw [map_sub,hz,map_one,sub_self])
  have := Ideal.Quotient.eq_zero_iff_mem.mpr (I.mem_of_dvd h hi)
  rwa [map_sub,map_one,sub_eq_zero] at this

lemma regular_seed {z v : G} (hz : red z = 1) (hv : red v = 0) :
    ∃ t : G, ρ-t^2 ≠ 0 ∧ IsCoprime (2*z*(ρ-t^2)) (run z v t) := by
  classical
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have hr : red ρ = 0 := by decide
  have hd : z^2-ρ ≠ 0 := by
    intro h
    have h' := congrArg red h
    simp only [map_sub,red_sq,hz,hr,map_zero,sub_zero] at h'
    exact one_ne_zero h'
  let f := fun I : Ideal G => if ρ ∈ I ∨ (z ∈ I ∧ v-1 ∈ I) then (1:G) else 0
  obtain ⟨t,ht⟩ := choose_moduli (mul_ne_zero (mul_ne_zero ram_prime.ne_zero hn) hd) f
  refine ⟨t,?_,?_⟩
  · intro h
    have he := (sub_eq_zero.mp h).symm
    rcases ram_prime.irreducible.isUnit_or_isUnit (show ρ = t*t by rw [←sq,he]) with hu|hu <;>
      exact ram_prime.not_isUnit (he ▸ hu.pow 2)
  rw [← Ideal.isCoprime_span_singleton_iff,Ideal.isCoprime_iff_sup_eq]
  by_contra hm
  obtain ⟨I,hi,hle⟩ := Ideal.exists_le_maximal _ hm
  let q := Ideal.Quotient.mk I
  have h₁ : q (2*z*(ρ-t^2)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    ((Ideal.span_singleton_le_iff_mem _).mp (sup_le_iff.mp hle).1)
  have h₂ : q (run z v t) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    ((Ideal.span_singleton_le_iff_mem _).mp (sup_le_iff.mp hle).2)
  have ht' (h : q (ρ*z*(z^2-ρ)) = 0) : q t = q (f I) :=
    sub_eq_zero.mp ((map_sub q t (f I)).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (ht I hi (Ideal.Quotient.eq_zero_iff_mem.mp h))))
  have mem (x : G) : x ∈ I ↔ q x = 0 := Ideal.Quotient.eq_zero_iff_mem.symm
  unfold run at h₂
  simp only [map_mul,map_sub,map_add,map_pow,map_ofNat] at h₁ h₂
  by_cases hρ : q ρ = 0
  · have hρ' := (mem ρ).mpr hρ
    have hz' : q z = 1 := parity_mod hρ' hz
    have hv' : q v = 0 := (mem v).mp (I.mem_of_dvd ((ram v).mpr hv) hρ')
    have h2 : (2 : G ⧸ I) = 0 := by
      rw [← map_ofNat q]
      exact (mem _).mp (I.mem_of_dvd ((ram 2).mpr (by decide)) hρ')
    simp [hρ,hz',hv',h2] at h₂
  have h2 : (2 : G ⧸ I) ≠ 0 := by
    intro h
    apply hρ
    apply sq_eq_zero_iff.mp
    rw [← map_pow, show ρ^2=2*(⟨0,1⟩:G) by decide,map_mul,map_ofNat,h,zero_mul]
  by_cases hz0 : q z = 0
  · have he := ht' (by rw [map_mul,map_mul,hz0,mul_zero,zero_mul])
    simp only [f,mem,hρ,hz0,map_sub,map_one,sub_eq_zero,false_or,true_and] at he
    by_cases hv1 : q v = 1
    · simp [hv1] at he
      simp [hv1,hz0,he] at h₂
    · simp [hv1] at he
      simp [hz0,he] at h₂
      exact hv1 (mul_left_cancel₀ hρ (by linear_combination -h₂))
  have he := (mul_eq_zero.mp h₁).resolve_left (mul_ne_zero h2 hz0)
  have ht2 := sub_eq_zero.mp he
  have ht3 : q z = q t := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    rw [he,zero_mul,sub_zero,ht2] at h₂
    linear_combination h₂))
  have htf := ht' (by rw [map_mul,map_sub,map_pow,ht3,ht2,sub_self,mul_zero])
  simp [f,mem,hρ,hz0] at htf
  exact hz0 (ht3.trans htf)

theorem triangular (hp : Progression) {z v : G} (hz : red z = 1) (hv : red v = 0) :
    Split z 0 v := by
  obtain ⟨t,ha,hc⟩ := regular_seed hz hv
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  obtain ⟨w,hw⟩ := hp _ _ (mul_ne_zero (mul_ne_zero (by decide) hn) ha) hc
  refine ⟨t+(ρ-t^2)*w,ρ-t^2,1-2*t*w-(ρ-t^2)*w^2,?_,?_⟩
  · convert ram_prime using 1
    unfold Q
    ring
  · convert hw using 1
    unfold Q run
    ring


/-- Coordinates of conjugation by a determinant-one matrix. -/
def diag (a b c d z u v : G) := (a*d+b*c)*z + b*d*v - a*c*u
def upper (a b z u v : G) := a^2*u-2*a*b*z-b^2*v
def lower (c d z u v : G) := d^2*v+2*c*d*z-c^2*u

lemma q_conj {a b c d : G} (hd : a*d-b*c=1) (z u v : G) :
    Q (diag a b c d z u v) (upper a b z u v) (lower c d z u v) = Q z u v := by
  calc
    _ = (a*d-b*c)^2 * Q z u v := by unfold Q diag upper lower; ring
    _ = _ := by rw [hd,one_pow,one_mul]

theorem conjugate {a b c d z u v : G} (hd : a*d-b*c=1) (h : Split z u v) :
    Split (diag a b c d z u v) (upper a b z u v) (lower c d z u v) := by
  obtain ⟨x,y,r,h₁,h₂⟩ := h
  refine ⟨diag a b c d x y r,upper a b x y r,lower c d x y r,
    by rwa [q_conj hd],?_⟩
  rw [show diag a b c d z u v - diag a b c d x y r = diag a b c d (z-x) (u-y) (v-r)
       by unfold diag; ring,
      show upper a b z u v - upper a b x y r = upper a b (z-x) (u-y) (v-r)
       by unfold upper; ring,
      show lower c d z u v - lower c d x y r = lower c d (z-x) (u-y) (v-r)
       by unfold lower; ring, q_conj hd]
  exact h₂

lemma unchange {a b c d z u v : G} (hd : a*d-b*c=1)
    (h : Split (diag d (-b) (-c) a z u v) (upper d (-b) z u v) (lower (-c) a z u v)) :
    Split z u v := by
  have hi := conjugate hd h
  convert hi using 1
  · unfold diag upper lower
    linear_combination -z*(a*d-b*c+1)*hd
  · unfold diag upper lower
    linear_combination -u*(a*d-b*c+1)*hd
  · unfold diag upper lower
    linear_combination -v*(a*d-b*c+1)*hd

lemma basis_of_eigen {z u v w : G} (hu : u ≠ 0) (hs : w^2 = Q z u v) :
    ∃ a b c d : G, a*d-b*c=1 ∧ z*a+u*c=w*a ∧ v*a-z*c=w*c := by
  let g := IsBezout.gcd u (w-z)
  obtain ⟨a,ha⟩ : g ∣ u := IsBezout.gcd_dvd_left _ _
  obtain ⟨c,hc⟩ : g ∣ w-z := IsBezout.gcd_dvd_right _ _
  obtain ⟨s,t,ht⟩ : ∃ s t : G, s*u+t*(w-z)=g := IsBezout.gcd_eq_sum _ _
  have hg : g ≠ 0 := by intro he; simp [he] at ha; contradiction
  refine ⟨a,-t,c,s,mul_left_cancel₀ hg ?_,mul_left_cancel₀ hg ?_,mul_left_cancel₀ hg ?_⟩
  · linear_combination ht - s*ha - t*hc
  · linear_combination (w-z)*ha - u*hc
  · unfold Q at hs
    linear_combination -v*ha + (z+w)*hc - hs

theorem square_split (hp : Progression) {z u v : G} (he : Exceptional z u v)
    (hs : IsSquare (Q z u v)) : Split z u v := by
  obtain ⟨hz,hu,hv⟩ := he
  by_cases h : u = 0
  · subst u
    exact triangular hp hz hv
  obtain ⟨w,hw⟩ := hs
  obtain ⟨a,b,c,d,hd,h₁,h₂⟩ := basis_of_eigen h (by rw [sq,hw])
  apply unchange hd
  have hdg : diag d (-b) (-c) a z u v = w := by
    unfold diag
    linear_combination d*h₁ - b*h₂ + w*hd
  have hlow : lower (-c) a z u v = 0 := by
    unfold lower
    linear_combination a*h₂ - c*h₁
  rw [hdg,hlow]
  apply transpose
  apply triangular hp
  · rw [← red_sq,sq,← hw]
    simp [Q,hz,hu,hv]
  · simp [upper,map_ofNat,show (2:ZMod 2)=0 by decide,hz,hu,hv]

end GaussianTrace
