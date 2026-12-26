import SeriesCost

/-! An unequal cut at arbitrary prime-ideal depth forces all tails to factor. -/
noncomputable section
namespace SeriesLift.Double
open PowerSeries
variable {R : Type} [CommRing R] {I : Ideal R} {a b : R}
variable {d : ℕ}


theorem PowerNode.obstruct {f : PowerSeries R} (N : PowerNode I d a b)
    (h₀ : constantCoeff f = a*b) (h₁ : coeff 1 f ∈ I^d) (hf : coeff 1 f ∉ I^(d+1)) :
    ¬ Irreducible f := by
  intro hir
  obtain ⟨g,h,he,hg,hh⟩ := N.factor h₀ h₁ hf
  have h := hir.isUnit_or_isUnit he
  rw [isUnit_iff_constantCoeff,isUnit_iff_constantCoeff,hg,hh] at h
  rcases h with ha|hb
  · exact N.max.ne_top (I.eq_top_of_isUnit_mem
      (Ideal.pow_le_self (Nat.succ_ne_zero _) N.small) ha)
  exact N.max.ne_top (I.eq_top_of_isUnit_mem (Ideal.pow_le_self N.pos.ne' N.member) hb)

theorem powerNode_of_sup (hi : I.IsMaximal) (hd : 0 < d)
    (he : I^d = Ideal.span {b} ⊔ Ideal.span {a}) (ha : a ∈ I^(d+1)) :
    PowerNode I d a b := by
  refine ⟨hi,hd,ha,?_,?_,?_⟩
  · rw [he]
    exact (le_sup_left : Ideal.span {b} ≤ Ideal.span {b} ⊔ Ideal.span {a})
      (Ideal.mem_span_singleton_self _)
  · intro x hx
    rw [he] at hx
    obtain ⟨y,hy,z,hz,hyz⟩ := Submodule.mem_sup.mp hx
    obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp hy
    obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hz
    exact ⟨u,v,by rw [mul_comm u,mul_comm v,hyz]⟩
  · rw [pow_succ,he,Ideal.sup_mul] at ha
    obtain ⟨y,hy,z,hz,hz'⟩ := Submodule.mem_sup.mp ha
    obtain ⟨w,hw,rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
    obtain ⟨v,hv,rfl⟩ := Ideal.mem_span_singleton_mul.mp hz
    refine ⟨w,hw,v-1,?_,by linear_combination hz'⟩
    intro hh'
    apply (Ideal.isMaximal_iff.mp hi).1
    simpa using I.sub_mem hv hh'

theorem cut_obstruct {f : PowerSeries R} (hi : I.IsMaximal) (hd : 0 < d)
    (he : I^d = Ideal.span {b} ⊔ Ideal.span {a}) (ha : a ∈ I^(d+1))
    (h₀ : constantCoeff f = a*b) (h₁ : coeff 1 f ∈ I^d) (hf : coeff 1 f ∉ I^(d+1)) :
    ¬ Irreducible f :=
  (powerNode_of_sup hi hd he ha).obstruct h₀ h₁ hf

theorem principal_cut [IsDedekindDomain R] {k : ℕ} {f : PowerSeries R}
    (hi : I.IsMaximal) (hd : 0 < d) (hk : 2*d < k)
    (hz : constantCoeff f ∈ I^k) (hz' : constantCoeff f ∉ I^(k+1))
    (hu : coeff 1 f ∈ I^d) (hu' : coeff 1 f ∉ I^(d+1))
    (hp : (I^d).IsPrincipal ∨ (I^(k-d)).IsPrincipal) : ¬ Irreducible f := by
  have ha' : I^(k-d) ≤ I^(d+1) := Ideal.pow_le_pow_right (by omega)
  rcases hp with h|h
  · obtain ⟨b,hb⟩ := (Submodule.isPrincipal_iff _).mp h
    rw [Ideal.submodule_span_eq] at hb
    have hmem : constantCoeff f ∈ Ideal.span {b} * I^(k-d) := by
      rw [← hb,← pow_add,show d+(k-d)=k by omega]
      exact hz
    obtain ⟨a,ha,he⟩ := Ideal.mem_span_singleton_mul.mp hmem
    refine cut_obstruct (a:=a) (b:=b) hi hd ?_ (ha' ha) ?_ hu hu'
    · rw [← hb, sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.pow_le_pow_right (by omega : d ≤ k-d) ha))]
    exact he.symm.trans (mul_comm b a)
  obtain ⟨a,ha⟩ := (Submodule.isPrincipal_iff _).mp h
  rw [Ideal.submodule_span_eq] at ha
  have hmem : constantCoeff f ∈ Ideal.span {a} * I^d := by
    rw [← ha,← pow_add,show (k-d)+d=k by omega]
    exact hz
  obtain ⟨b,hb,he⟩ := Ideal.mem_span_singleton_mul.mp hmem
  have hm : a ∈ I^(k-d) := by rw [ha];exact Ideal.mem_span_singleton_self _
  have hb' : b ∉ I^(d+1) := by
    intro h
    apply hz'
    rw [← he,show k+1=(k-d)+(d+1) by omega,pow_add]
    exact Ideal.mul_mem_mul hm h
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hb)
  have hj : ¬ J ≤ I := by
    intro hle
    apply hb'
    apply (Ideal.span_singleton_le_iff_mem _).mp
    rw [hJ,pow_succ]
    exact Ideal.mul_mono le_rfl hle
  have hc : IsCoprime I J := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra h
    exact hj ((hi.eq_of_le h le_sup_left).symm ▸ (le_sup_right : J ≤ I ⊔ J))
  refine cut_obstruct (a:=a) (b:=b) hi hd ?_ (ha' hm) he.symm hu hu'
  have h : I^(k-d-d) ⊔ J = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hc.pow_left
  rw [hJ,← ha,show k-d=d+(k-d-d) by omega,pow_add,sup_comm,← Ideal.mul_sup,h,Ideal.mul_top]

end SeriesLift.Double
