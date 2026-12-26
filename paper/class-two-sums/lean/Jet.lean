import Cut
/-! Realizing the first two coefficients by a quadratic over D5. -/
noncomputable section
namespace SeriesLift.Double
open Plane PowerSeries
variable {R : Type} [CommRing R] {I : Ideal R} {a b : R} {i j : ℕ}

def AtOrder (I : Ideal R) (a : R) (i : ℕ) : Prop := a ∈ I^i ∧ a ∉ I^(i+1)
def ForbiddenCut (z u : R) := ∃ (I : Ideal R) (i k : ℕ), I.IsMaximal ∧
  0 < i ∧ 2*i < k ∧ AtOrder I z k ∧ AtOrder I u i ∧
  ((I^i).IsPrincipal ∨ (I^(k-i)).IsPrincipal)

lemma necessary_cut [IsDedekindDomain R] {f : PowerSeries R} (hf : Irreducible f) :
    ¬ ForbiddenCut (constantCoeff f) (coeff 1 f) := by
  rintro ⟨I,d,k,hi,hd,hk,hz,hu,hp⟩
  exact principal_cut hi hd hk hz.1 hz.2 hu.1 hu.2 hp hf

private lemma miss_unit [Nontrivial R] [Finite R] (v : R)
    (hd : ¬ IsUnit (2:R) → ∃ δ : R, δ ≠ 0 ∧ δ^2=0) :
    ∃ w : R, IsUnit w ∧ ∀ y : R, y*(v-y) ≠ w := by
  classical
  by_contra! h
  let S := {x : R // IsUnit x}
  have H (w : S) : ∃ x : S, x.val*(v-x.val)=w.val := by
    obtain ⟨x,hx⟩ := h w.val w.property
    have hx' : IsUnit (x*(v-x)) := hx.symm ▸ w.property
    exact ⟨⟨x,isUnit_of_dvd_unit (dvd_mul_right _ _) hx'⟩,hx⟩
  choose g hg using H
  have inj : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    rw [← hg x,← hg y,he]
  have sur := Finite.surjective_of_injective inj
  have uniq (x y : R) (hx : IsUnit x) (hy : IsUnit y)
      (he : x*(v-x) = y*(v-y)) : x=y := by
    obtain ⟨a,ha⟩ := sur ⟨x,hx⟩
    obtain ⟨b,hb⟩ := sur ⟨y,hy⟩
    have he' : a=b := Subtype.ext (show a.val=b.val by rw [← hg a,← hg b,ha,hb];exact he)
    exact congrArg Subtype.val (ha.symm.trans ((congrArg g he').trans hb))
  have all (x : R) (hx : IsUnit x) : IsUnit (x*(v-x)) := by
    obtain ⟨a,ha⟩ := sur ⟨x,hx⟩
    have hh := hg a
    rw [ha] at hh
    exact hh.symm ▸ a.property
  have ht := all 1 isUnit_one
  rw [one_mul] at ht
  have hv := uniq 1 (v-1) isUnit_one ht (by ring)
  have hv' : v = 2 := by linear_combination -hv
  have two : ¬ IsUnit (2:R) := by
    intro hu
    have hzero := all 2 hu
    rw [hv',sub_self,mul_zero] at hzero
    exact not_isUnit_zero hzero
  obtain ⟨δ,hδ,hδ'⟩ := hd two
  have hprod : (1+δ)*(v-(1+δ))=1 := by rw [hv'];linear_combination -hδ'
  have hu : IsUnit (1+δ) := isUnit_of_dvd_unit ⟨v-(1+δ),hprod.symm⟩ isUnit_one
  have he := uniq (1+δ) 1 hu isUnit_one (by rw [hprod,hv'];ring)
  exact hδ (by linear_combination he)

private lemma pmem_iff {K : Ideal R} (a : R) : a ∈ K ↔ P a ≤ K :=
  (Ideal.span_singleton_le_iff_mem _).symm

private lemma get_order [IsDedekindDomain R] (hp : Prime I) (ha : a ≠ 0) (h : a ∈ I) :
    ∃ n : ℕ, 0 < n ∧ AtOrder I a n := by
  have pn : P a ≠ 0 := fun e => ha (Ideal.span_singleton_eq_bot.mp e)
  have hf := FiniteMultiplicity.of_prime_left hp pn
  have hd := Ideal.dvd_iff_le.mpr ((pmem_iff a).mp h)
  refine ⟨_,multiplicity_pos_of_dvd hd hf,?_,?_⟩
  · obtain ⟨A,hA,_⟩ := hf.exists_eq_pow_mul_and_not_dvd
    rw [pmem_iff,← Ideal.dvd_iff_le]
    exact ⟨A,hA⟩
  · rw [pmem_iff,← Ideal.dvd_iff_le]
    exact hf.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)

private lemma AtOrder.parts [IsDedekindDomain R] (h : AtOrder I a i) :
    ∃ A, P a = I^i * A ∧ ¬ I ∣ A := by
  obtain ⟨A,hA⟩ := Ideal.dvd_iff_le.mpr ((pmem_iff a).mp h.1)
  refine ⟨A,hA,?_⟩
  intro h'
  apply h.2
  rw [pmem_iff,hA,pow_succ]
  exact Ideal.mul_mono le_rfl (Ideal.dvd_iff_le.mp h')

private lemma AtOrder.prod [IsDedekindDomain R] (hp : Prime I)
    (h : AtOrder I a i) (h' : AtOrder I b j) : AtOrder I (a*b) (i+j) := by
  obtain ⟨A,hA,ha⟩ := h.parts
  obtain ⟨B,hB,hb⟩ := h'.parts
  have he : P (a*b) = I^(i+j)*(A*B) := by rw [← Pprod,hA,hB,pow_add];ring
  unfold AtOrder
  rw [pmem_iff,pmem_iff,he,pow_succ,← Ideal.dvd_iff_le,← Ideal.dvd_iff_le,
    mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)]
  exact ⟨dvd_mul_right _ _,fun h => (hp.dvd_or_dvd h).elim ha hb⟩

private lemma AtOrder.unique (h : AtOrder I a i) (h' : AtOrder I a j) : i=j := by
  rcases lt_trichotomy i j with he|he|he
  · exact (h.2 (Ideal.pow_le_pow_right he h'.1)).elim
  · exact he
  exact (h'.2 (Ideal.pow_le_pow_right he h.1)).elim

private lemma AtOrder.linear [IsDedekindDomain R] {x y : R}
    (hp : Prime I) (h : AtOrder I a i) (h' : AtOrder I b j) (hij : i < j)
    (hy : y ∉ I) : AtOrder I (x*b+y*a) i := by
  have h₀ : AtOrder I y 0 := ⟨by simp,by simpa using hy⟩
  have h₁ : AtOrder I (y*a) i := by simpa using h₀.prod hp h
  have hx : x*b ∈ I^(i+1) := (I^(i+1)).mul_mem_left _ (Ideal.pow_le_pow_right hij h'.1)
  refine ⟨(I^i).add_mem (Ideal.pow_le_pow_right (Nat.le_succ _) hx) h₁.1,?_⟩
  intro hm
  exact h₁.2 (by simpa using (I^(i+1)).sub_mem hm hx)

private lemma order_pure [IsDedekindDomain R] (hm : I.IsMaximal) (hi : 0 < i)
    (h : AtOrder I a i) (ha : AtomicBlock a) (hp : (I^i).IsPrincipal) :
    P a = I^i := by
  obtain ⟨v,hv⟩ := (Submodule.isPrincipal_iff _).mp hp
  rw [Ideal.submodule_span_eq] at hv
  have hv' : v ∈ I^i := by rw [hv];exact Ideal.mem_span_singleton_self _
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (hv ▸ h.1 : a ∈ Ideal.span {v})
  have hn : w ∉ I := fun he => h.2 (by rw [hw,pow_succ];exact Ideal.mul_mem_mul hv' he)
  have hc : IsCoprime I (P w) := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra htop
    have he := hm.eq_of_le htop le_sup_left
    exact hn ((pmem_iff w).mpr (le_sup_right.trans he.ge))
  have hw' := (ha.2 _ _ hw ((Ideal.isCoprime_span_singleton_iff _ _).mp
    (hv ▸ hc.pow_left (m:=i)))).resolve_left
    (fun hu => hm.ne_top (I.eq_top_of_isUnit_mem (Ideal.pow_le_self hi.ne' hv') hu))
  rw [hw,← Pprod,show P w=⊤ from Ideal.span_singleton_eq_top.mpr hw',Ideal.mul_top,hv]
  rfl

private lemma half_pure [IsDedekindDomain R] (hm : I.IsMaximal)
    (hi : 0 < i) (hj : 0 < j) (h : AtOrder I a i) (h' : AtOrder I b j)
    (ha : AtomicBlock (a*b)) (hp : (I^(i+j)).IsPrincipal) (hp' : Prime I) :
    P a = I^i ∧ P b = I^j := by
  obtain ⟨A,hA,_⟩ := h.parts
  obtain ⟨B,hB,_⟩ := h'.parts
  have he : I^(i+j)*(A*B) = I^(i+j)*1 := by
    rw [mul_one]
    apply Eq.trans _ (order_pure hm (by omega : 0 < i+j) (h.prod hp' h') ha hp)
    rw [← Pprod,hA,hB,pow_add]
    ring
  have hab := mul_left_cancel₀ (pow_ne_zero _ hp'.ne_zero) he
  rw [hA,hB,Ideal.isUnit_iff.mp (IsUnit.of_mul_eq_one B hab),
    Ideal.isUnit_iff.mp (IsUnit.of_mul_eq_one A ((mul_comm B A).trans hab)),
    Ideal.mul_top,Ideal.mul_top]
  exact ⟨rfl,rfl⟩

private lemma princ_even {I : Ideal D5} {i : ℕ} (hi : i%2=0) : (I^i).IsPrincipal := by
  obtain ⟨x,hx⟩ := (Submodule.isPrincipal_iff _).mp (squares5 I)
  rw [Ideal.submodule_span_eq] at hx
  rw [show i=2*(i/2) by omega,pow_mul,hx,Ideal.span_singleton_pow]
  exact (Submodule.isPrincipal_iff _).mpr ⟨_,rfl⟩

private lemma unequal {I : Ideal D5} {a b x y : D5}
    (hp : Prime I) (hi : 0 < i) (hij : i < j)
    (h : AtOrder I a i) (h' : AtOrder I b j)
    (ha : AtomicBlock (a*b)) (hy : y ∉ I) :
    ForbiddenCut (a*b) (x*b+y*a) := by
  have := ded5
  have hm := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  refine ⟨I,i,i+j,hm,hi,by omega,h.prod hp h',h.linear hp h' hij hy,?_⟩
  rw [show i+j-i=j by omega]
  by_cases he : i%2=0
  · exact .inl (princ_even he)
  by_cases hf : j%2=0
  · exact .inr (princ_even hf)
  have hpow := half_pure hm hi (by omega) h h' ha (princ_even (by omega)) hp
  exact .inl (by rw [← hpow.1];exact (Submodule.isPrincipal_iff _).mpr ⟨_,rfl⟩)

private lemma coeff_two (g h : PowerSeries R) :
    coeff 2 (g*h) = constantCoeff g*coeff 2 h + coeff 1 g*coeff 1 h + coeff 2 g*constantCoeff h := by
  rw [coeff_mul]
  simp [show Finset.HasAntidiagonal.antidiagonal (2:ℕ) = ({(0,2),(1,1),(2,0)} : Finset (ℕ × ℕ)) by decide,
    coeff_zero_eq_constantCoeff,add_assoc]

private lemma escape_half {I : Ideal D5} (hp : Prime I) (hi : 0 < i)
    (hpr : (I^i).IsPrincipal) (v : D5) (e : D5ˣ) :
    ∃ w : D5, w ∉ I ∧ ∀ y : D5, y*(v-y) - ↑e*w ∉ I^i := by
  have := ded5
  have := finite5
  have hm := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  have hl : I^i ≤ I := Ideal.pow_le_self hi.ne'
  have hne : I^i ≠ ⊤ := fun h => hm.ne_top (top_unique (h ▸ hl))
  let Q := D5 ⧸ I^i
  let f := Ideal.Quotient.mk (I^i)
  let : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hne
  let : Finite Q := Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero i hp.ne_zero)
  have hd (h : ¬ IsUnit (2:Q)) : ∃ δ : Q, δ ≠ 0 ∧ δ^2=0 := by
    have h2 : 2 ≤ i := by
      by_contra hn
      have he : i=1 := by omega
      have hi2 : (2:D5) ∈ I := by
        by_contra hn'
        apply h
        obtain ⟨y,u,hu,hy⟩ := hm.exists_inv hn'
        have hu' : f u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa [he] using hu)
        have hh := congrArg f hy
        rw [map_add,map_mul,map_ofNat,hu',add_zero,map_one] at hh
        exact IsUnit.of_mul_eq_one (f y) ((mul_comm ..).trans hh)
      have heq := hm.eq_of_le
        ((Ideal.isPrime_of_prime ram_prime).isMaximal ram_prime.ne_zero).ne_top
        (two5 I ram5 hm ((Ideal.isPrime_of_prime ram_prime).isMaximal ram_prime.ne_zero)
          hi2 ((ram_mem _).mpr (by decide)))
      exact ram_nonprincipal (by simpa [he,heq] using hpr)
    have hlt : ¬ I^(i-1) ≤ I^i := by
      intro hh
      have he := le_antisymm hh (Ideal.pow_le_pow_right (by omega))
      have he' := congrArg (multiplicity I) he
      rw [multiplicity_pow_self_of_prime hp,multiplicity_pow_self_of_prime hp] at he'
      omega
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hlt
    refine ⟨f x,mt Ideal.Quotient.eq_zero_iff_mem.mp hx',?_⟩
    rw [← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hh := Ideal.pow_mem_pow hx 2
    rw [← pow_mul] at hh
    exact Ideal.pow_le_pow_right (by omega : i ≤ (i-1)*2) hh
  obtain ⟨w,hw,hw'⟩ := miss_unit (f v) hd
  obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective (I:=I^i) w
  let a : D5 := ↑(e⁻¹)*r
  have ha : f (↑e*a) = w := by
    unfold a
    rw [← mul_assoc,Units.mul_inv,one_mul]
    exact hr
  refine ⟨a,?_,?_⟩
  · intro h
    have : Nontrivial (D5 ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hm.ne_top
    have hh := hw.map (Ideal.Quotient.factor hl)
    apply hh.ne_zero
    rw [← ha,Ideal.Quotient.factor_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_left _ h)
  intro y hy
  have he := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr hy
  apply hw' (f y)
  rw [← ha,← map_sub,← map_mul]
  exact he

private def Collision (z u w : D5) := ∃ (I : Ideal D5) (i : ℕ) (a b x y : D5),
  Prime I ∧ 0 < i ∧ P a = I^i ∧ P b = I^i ∧ z = a*b ∧ u = x*b+y*a ∧ w-x*y ∈ I^i

private lemma collision_of_product {a b x y s t : D5}
    (hz : a*b ≠ 0) (ha : AtomicBlock (a*b))
    (hn : ¬ ForbiddenCut (a*b) (x*b+y*a))
    (hw : ∀ I : Ideal D5, I.IsMaximal → a*b ∈ I → a*t+x*y+s*b ∉ I)
    (h₁ : ¬ IsUnit a) (h₂ : ¬ IsUnit b) : Collision (a*b) (x*b+y*a) (a*t+x*y+s*b) := by
  have := ded5
  have hc : ¬ IsCoprime a b := fun h => h₂ ((ha.2 _ _ rfl h).resolve_left h₁)
  obtain ⟨I,hi,hm,hm'⟩ := missing hc
  have hp : Prime I := Ideal.prime_of_isPrime
    (fun h => left_ne_zero_of_mul hz (by simpa [h] using hm)) hi.isPrime
  have hxy : x*y ∉ I := fun h => hw I hi (I.mul_mem_left _ hm')
    (I.add_mem (I.add_mem (I.mul_mem_right _ hm) h) (I.mul_mem_left _ hm'))
  obtain ⟨i,hi',h⟩ := get_order hp (left_ne_zero_of_mul hz) hm
  obtain ⟨j,hj,h'⟩ := get_order hp (right_ne_zero_of_mul hz) hm'
  rcases lt_trichotomy i j with hlt|he|hgt
  · exact (hn (unequal hp hi' hlt h h' ha (fun h => hxy (I.mul_mem_left _ h)))).elim
  · subst j
    obtain ⟨hA,hB⟩ := half_pure hi hi' hj h h' ha (princ_even (by omega)) hp
    refine ⟨I,i,a,b,x,y,hp,hi',hA,hB,rfl,rfl,?_⟩
    convert (I^i).add_mem ((I^i).mul_mem_right t h.1) ((I^i).mul_mem_left s h'.1) using 1
    ring
  · apply False.elim
    apply hn
    rw [mul_comm a b,add_comm]
    exact unequal hp hj hgt h' h (by rwa [mul_comm]) (fun h => hxy (I.mul_mem_right _ h))

private lemma no_collision {f : PowerSeries D5} (hz : constantCoeff f ≠ 0)
    (ha : AtomicBlock (constantCoeff f)) (hn : ¬ ForbiddenCut (constantCoeff f) (coeff 1 f))
    (hw : ∀ I : Ideal D5, I.IsMaximal → constantCoeff f ∈ I → coeff 2 f ∉ I)
    (hc : ¬ Collision (constantCoeff f) (coeff 1 f) (coeff 2 f)) : Irreducible f := by
  refine ⟨fun h => ha.1 (isUnit_iff_constantCoeff.mp h),?_⟩
  intro g h he
  rw [isUnit_iff_constantCoeff,isUnit_iff_constantCoeff]
  by_contra! hu
  rw [he,map_mul] at hz ha hn hw hc
  rw [coeff_one_mul] at hn hc
  rw [coeff_two] at hw hc
  exact hc (collision_of_product hz ha hn hw hu.1 hu.2)

private lemma escape_collision {z u w₀ : D5} (hz : z ≠ 0) (hc : Collision z u w₀) :
    ∃ w : D5, w ≠ 0 ∧ (∀ I : Ideal D5, I.IsMaximal → z ∈ I → w ∉ I) ∧ ¬ Collision z u w := by
  have := ded5
  obtain ⟨I,i,a,b,x,y,hp,hi,hA,hB,hz',hu,_⟩ := hc
  have hm := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  have hZ : P z = I^(i+i) := by rw [hz',← Pprod,hA,hB,pow_add]
  have hpr : (I^i).IsPrincipal := by rw [← hA];exact (Submodule.isPrincipal_iff _).mpr ⟨_,rfl⟩
  obtain ⟨e,he⟩ := Ideal.span_singleton_eq_span_singleton.mp (hA.trans hB.symm)
  let v := x*↑e+y
  have huv : u=a*v := by rw [hu,← he];unfold v;ring
  obtain ⟨w,hw,hw'⟩ := escape_half hp hi hpr v e
  refine ⟨w,fun h => hw (h.symm ▸ I.zero_mem),?_,?_⟩
  · intro J hj hj'
    rwa [← same_support hm hj hZ hj']
  rintro ⟨J,j,c,d,r,s,hq,hjpos,hC,hD,he',hf,hw''⟩
  have hZ' : P z = J^(j+j) := by rw [he',← Pprod,hC,hD,pow_add]
  have hj := (Ideal.isPrime_of_prime hq).isMaximal hq.ne_zero
  have heq := same_support hm hj hZ (Ideal.pow_le_self (by omega : j+j ≠ 0)
    ((pmem_iff z).mpr hZ'.le))
  subst J
  have hk := congrArg (multiplicity I) (hZ.symm.trans hZ')
  rw [multiplicity_pow_self_of_prime hp,multiplicity_pow_self_of_prime hp] at hk
  have hji : j=i := by omega
  subst j
  obtain ⟨l,hl⟩ := Ideal.mem_span_singleton.mp ((pmem_iff c).mpr (hC.trans hA.symm).le)
  obtain ⟨m,hm'⟩ := Ideal.mem_span_singleton.mp ((pmem_iff d).mpr (hD.trans hA.symm).le)
  have han := left_ne_zero_of_mul (hz' ▸ hz : a*b ≠ 0)
  have hee : l*m=↑e := by
    apply mul_left_cancel₀ (mul_ne_zero han han)
    rw [hl,hm'] at he'
    rw [← he] at hz'
    linear_combination hz' - he'
  have hv : v=r*m+s*l := by
    apply mul_left_cancel₀ han
    rw [hl,hm'] at hf
    linear_combination hf - huv
  apply hw' (r*m)
  convert (I^i).mul_mem_left (-(↑e:D5)) hw'' using 1
  rw [hv]
  linear_combination r*s*hee

def quad5 (z u w : D5) : PowerSeries D5 := C z + C u * X + C w * X^2

lemma quad5_zero (z u w : D5) : constantCoeff (quad5 z u w) = z := by simp [quad5]

lemma quad5_one (z u w : D5) : coeff 1 (quad5 z u w) = u := by
  simp [quad5,coeff_C,coeff_X_pow]

lemma quad5_two (z u w : D5) : coeff 2 (quad5 z u w) = w := by
  simp [quad5,coeff_X_pow]

theorem quadratic_realization {z u : D5} (hz : z ≠ 0) (hs : Shape (P z))
    (hn : ¬ ForbiddenCut z u) : ∃ w : D5, w ≠ 0 ∧ Irreducible (quad5 z u w) := by
  have := ded5
  have ha := (block_shape twoClasses5 hz).mpr hs
  obtain ⟨w,hw,hi,hc⟩ : ∃ w : D5, w ≠ 0 ∧
      (∀ I : Ideal D5, I.IsMaximal → z ∈ I → w ∉ I) ∧ ¬ Collision z u w := by
    by_cases he : Collision z u 1
    · exact escape_collision hz he
    exact ⟨1,one_ne_zero,fun I h _ => fun h' => h.ne_top (I.eq_top_of_isUnit_mem h' isUnit_one),he⟩
  refine ⟨w,hw,no_collision ?_ ?_ ?_ ?_ ?_⟩
  · rwa [quad5_zero]
  · rwa [quad5_zero]
  · rwa [quad5_zero,quad5_one]
  · rwa [quad5_zero,quad5_two]
  · rwa [quad5_zero,quad5_one,quad5_two]

theorem lead_iff {z u : D5} (hz : z ≠ 0) :
    Lead z u ↔ Shape (P z) ∧ ¬ ForbiddenCut z u := by
  have := ded5
  constructor
  · rintro ⟨g,hg,rfl,rfl⟩
    exact ⟨(block_shape twoClasses5 hz).mp (block_needed hg),necessary_cut hg⟩
  rintro ⟨hs,hn⟩
  obtain ⟨w,_,hw⟩ := quadratic_realization hz hs hn
  exact ⟨_,hw,quad5_zero ..,quad5_one ..⟩

theorem zero_option_iff {z c : D5} (hz : z ≠ 0) :
    ZeroOption z c ↔ Shape (P z) ∧ (¬ ForbiddenCut z (c-1) ∨ ¬ ForbiddenCut z (c+1)) := by
  constructor
  · rintro ⟨s,hs,hm⟩
    obtain ⟨ha,hb⟩ := (lead_iff hz).mp hm
    refine ⟨ha,?_⟩
    rcases hs with rfl|rfl
    · exact .inl hb
    exact .inr (by rwa [sub_neg_eq_add] at hb)
  rintro ⟨ha,hb|hb⟩
  · exact ⟨1,.inl rfl,(lead_iff hz).mpr ⟨ha,hb⟩⟩
  exact ⟨-1,.inr rfl,(lead_iff hz).mpr ⟨ha,by rwa [sub_neg_eq_add]⟩⟩

theorem zero_option_zero (c : D5) :
    ZeroOption 0 c ↔ c = -2 ∨ c = 0 ∨ c = 2 := by
  have := domain5
  constructor
  · rintro ⟨s,hs,g,hg,hz,hc⟩
    have hu := signs5 _ ((zero_const_iff hz).mp hg)
    rw [hc] at hu
    rcases hs with rfl|rfl <;> rcases hu with h|h
    · right;right;linear_combination h
    · right;left;linear_combination h
    · right;left;linear_combination h
    · left;linear_combination h
  have aux (s : D5) (hs : s=1 ∨ s= -1) (ht : IsUnit (c-s)) : ZeroOption 0 c := by
    let g : PowerSeries D5 := C (c-s)*X
    have h₀ : constantCoeff g = 0 := by simp [g]
    have h₁ : coeff 1 g = c-s := by simp [g]
    exact ⟨s,hs,g,(zero_const_iff h₀).mpr (by rwa [h₁]),h₀,h₁⟩
  rintro (h|h|h)
  · apply aux (-1) (.inr rfl)
    rw [h,show (-2:D5)- -1 = -1 by ring]
    exact isUnit_neg_one
  · apply aux 1 (.inl rfl)
    rw [h,zero_sub]
    exact isUnit_neg_one
  apply aux 1 (.inl rfl)
  rw [h,show (2:D5)-1=1 by ring]
  exact isUnit_one

def ZeroTest (z c : D5) := if z=0 then c = -2 ∨ c=0 ∨ c=2 else
  Shape (P z) ∧ (¬ ForbiddenCut z (c-1) ∨ ¬ ForbiddenCut z (c+1))

theorem bounded_test (f : PowerSeries D5) (B : ℕ) :
    Within f B ↔ ZeroTest (constantCoeff f) (coeff 1 f) ∨ ShortPair (constantCoeff f) B := by
  rw [within_iff,ZeroTest]
  split
  next h => rw [h,zero_option_zero]
  next h => rw [zero_option_iff h]

private lemma ram_max : ram5.IsMaximal := by
  have := ded5
  exact (Ideal.isPrime_of_prime ram_prime).isMaximal ram_prime.ne_zero

private lemma ram_even {k : ℕ} (h : (ram5^k).IsPrincipal) : k%2=0 := by
  have := domain5
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < 2
    · interval_cases k
      · decide
      · exact (ram_nonprincipal (by simpa using h)).elim
    rw [show k=2+(k-2) by omega,pow_add,ram_square] at h
    have hh := ih (k-2) (by omega) (down (by decide : (2:D5) ≠ 0) h)
    omega

private lemma ram_pure {z : D5} {k : ℕ} (he : P z = ram5^k) : AtOrder ram5 z k := by
  have := ded5
  refine ⟨(pmem_iff z).mpr he.le,?_⟩
  rw [pmem_iff,he,pow_succ,← Ideal.dvd_iff_le]
  intro h
  have hh : ram5^k*ram5 ∣ ram5^k*1 := by rw [mul_one];exact h
  exact ram_prime.not_isUnit (isUnit_of_dvd_one
    ((mul_dvd_mul_iff_left (pow_ne_zero _ ram_prime.ne_zero)).mp hh))

private lemma ram_two : AtOrder ram5 2 2 := ram_pure ram_square.symm

private lemma ram_first (x : D5) (h : x ∈ ram5) (hy : x.im=1) : AtOrder ram5 x 1 := by
  refine ⟨by simpa using h,?_⟩
  rw [show (1:ℕ)+1=2 by rfl,ram_square]
  intro hd
  obtain ⟨y,hy'⟩ := Ideal.mem_span_singleton.mp hd
  rw [hy'] at hy
  change (2:D5).re*y.im + (2:D5).im*y.re = 1 at hy
  rw [show (2:D5).re=2 by decide,show (2:D5).im=0 by decide] at hy
  omega

/-- The additional restriction at the ramified prime applies only when 2 divides z. -/
def UniformZero (z : D5) := Slim (P z) ∧
  (z ∉ ram5^2 ∨ ∃ k : ℕ, 0 < k ∧ k ≤ 8 ∧ P z = ram5^k)

private lemma ram_limit {z : D5} (hz : z ≠ 0) (h5 : ZeroOption z 5)
    (hw : ZeroOption z ⟨0,1⟩) :
    z ∉ ram5^2 ∨ ∃ k : ℕ, 0 < k ∧ k ≤ 8 ∧ P z = ram5^k := by
  have := ded5
  by_cases hh : z ∈ ram5^2
  · right
    obtain ⟨k,hk,hz'⟩ := get_order ram_prime hz (Ideal.pow_le_self (by decide : 2 ≠ 0) hh)
    have hk2 : 2 ≤ k := by
      by_contra hn
      exact hz'.2 (Ideal.pow_le_pow_right (by omega : k+1 ≤ 2) hh)
    have he : k%2=0 := by
      by_contra hodd
      let c : D5 := ⟨0,1⟩
      have bad (u : D5) (hu : AtOrder ram5 u 1) : ForbiddenCut z u :=
        ⟨_,1,k,ram_max,by decide,by omega,hz',hu,.inr (princ_even (by omega))⟩
      rcases ((zero_option_iff (c:=c) hz).mp hw).2 with h₁|h₂
      · exact h₁ (bad _ (ram_first _ ((ram_mem _).mpr (by unfold c;decide)) (by rfl)))
      exact h₂ (bad _ (ram_first _ ((ram_mem _).mpr (by unfold c;decide)) (by rfl)))
    have hs := ((zero_option_iff hz).mp h5).1
    have ha := (block_shape twoClasses5 hz).mpr hs
    refine ⟨k,hk,?_,order_pure ram_max hk hz' ha (princ_even he)⟩
    by_contra hl
    have h₄ : AtOrder ram5 ((5:D5)-1) 4 := by
      rw [show (5:D5)-1=2*2 by decide]
      exact ram_two.prod ram_prime ram_two
    have h₃ : AtOrder ram5 3 0 := ⟨by simp,by rw [pow_one,ram_mem];decide⟩
    have h₆ : AtOrder ram5 ((5:D5)+1) 2 := by
      rw [show (5:D5)+1=2*3 by decide]
      exact ram_two.prod ram_prime h₃
    rcases ((zero_option_iff hz).mp h5).2 with h₁|h₂
    · exact h₁ ⟨_,4,k,ram_max,by decide,by omega,hz',h₄,.inl (princ_even (by decide))⟩
    exact h₂ ⟨_,2,k,ram_max,by decide,by omega,hz',h₆,.inl (princ_even (by decide))⟩
  exact .inl hh


private lemma forbidden_twice {z u : D5} (h : ForbiddenCut z u) :
    ∃ I : Ideal D5, Twice I z ∧ u ∈ I := by
  obtain ⟨I,i,k,hm,hi,hk,hz,hu,_⟩ := h
  exact ⟨I,⟨hm,Ideal.pow_le_pow_right (by omega : 2 ≤ k) hz.1⟩,Ideal.pow_le_self hi.ne' hu.1⟩

private lemma small_ram_cut {z u : D5} {k : ℕ} (hk : k ≤ 8)
    (he : P z = ram5^k) (h : ForbiddenCut z u) : AtOrder ram5 u 2 := by
  obtain ⟨I,d,j,hm,hd,hj,hz,hu,hp⟩ := h
  have heq := same_support ram_max hm he (Ideal.pow_le_self (by omega : j ≠ 0) hz.1)
  subst I
  have hjk := hz.unique (ram_pure he)
  have hev : k%2=0 := ram_even (by rw [← he];exact (Submodule.isPrincipal_iff _).mpr ⟨_,rfl⟩)
  have hd2 : d=2 := by
    rcases hp with h|h
    · have := ram_even h
      omega
    have := ram_even h
    omega
  rwa [hd2] at hu

private lemma opposite_two (c : D5) (h₁ : AtOrder ram5 (c-1) 2)
    (h₂ : AtOrder ram5 (c+1) 2) : False := by
  obtain ⟨x,hx⟩ := Ideal.mem_span_singleton.mp (ram_square ▸ h₁.1 : c-1 ∈ P 2)
  have hx' : x ∉ ram5 := by
    intro h
    exact h₁.2 (by rw [hx,pow_succ];exact Ideal.mul_mem_mul ram_two.1 h)
  have hy : x+1 ∈ ram5 := by
    rw [ram_mem,map_add,map_one]
    rw [ram_mem] at hx'
    exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a+1=0) _ hx'
  have he : c+1=2*(x+1) := by linear_combination hx
  exact h₂.2 (by rw [he,pow_succ];exact Ideal.mul_mem_mul ram_two.1 hy)

theorem uniform_zero_iff {z : D5} (hz : z ≠ 0) :
    (∀ c, ZeroOption z c) ↔ UniformZero z := by
  have := ded5
  refine ⟨fun h => ⟨necessary_slim hz h,ram_limit hz (h _) (h _)⟩,?_⟩
  rintro ⟨hs,hr⟩ c
  have hsq : Squares D5 := fun K _ => squares5 K
  rw [← linked_slim twoClasses5 hsq hz,linked_iff hsq] at hs
  rw [zero_option_iff hz]
  refine ⟨(block_shape twoClasses5 hz).mp hs.1,?_⟩
  by_contra! hh
  rcases hr with hr|⟨k,_,hk,he⟩
  · obtain ⟨I,hi,h₁⟩ := forbidden_twice hh.1
    obtain ⟨J,hj,h₂⟩ := forbidden_twice hh.2
    have he := hs.2 _ _ hi hj
    subst J
    have h2 : (2:D5) ∈ I := by
      convert I.sub_mem h₂ h₁ using 1
      ring
    have heq := hi.1.eq_of_le ram_max.ne_top
      (two5 I ram5 hi.1 ram_max h2 ((ram_mem _).mpr (by decide)))
    subst I
    exact hr hi.2
  exact opposite_two c (small_ram_cut hk he hh.1) (small_ram_cut hk he hh.2)

theorem within_all_iff {z : D5} (hz : z ≠ 0) (B : ℕ) :
    (∀ f : PowerSeries D5, constantCoeff f=z → Within f B) ↔ UniformZero z ∨ ShortPair z B := by
  rw [← uniform_zero_iff hz]
  constructor
  · intro h
    by_cases hb : ShortPair z B
    · exact .inr hb
    left
    intro c
    have hh := (within_iff _ B).mp (h (line z c) (by simp [line]))
    simp only [line,map_add,map_mul,constantCoeff_C,constantCoeff_X,mul_zero,add_zero,
      coeff_C,one_ne_zero,ite_false,coeff_C_mul,coeff_one_X,mul_one,zero_add] at hh
    exact hh.resolve_right hb
  rintro (h|h) f hf <;> rw [within_iff,hf]
  · exact .inl (h _)
  exact .inr h

private lemma order_one_slim {z : D5} (hr : z ∈ ram5) (hr' : z ∉ ram5^2)
    (hs : Shape (P z)) : Slim (P z) := by
  have := ded5
  have aux {A B : Ideal D5} (h : ram5 ∣ A) (hc : Chunk A) (he : P z = A*B) : Prime A := by
    obtain ⟨p,hp,k,hk,rfl⟩ := hc
    have heq := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero |>.eq_of_le
      ram_max.ne_top (Ideal.dvd_iff_le.mp (ram_prime.dvd_of_dvd_pow h))
    subst p
    have hk1 : k=1 := by
      by_contra hn
      apply hr'
      rw [pmem_iff,he]
      exact Ideal.mul_le_left.trans (Ideal.pow_le_pow_right (by omega))
    rwa [hk1,pow_one]
  rcases hs with h|⟨A,B,ha,hb,hc,hn,hn',he⟩
  · exact .inl h
  have hd : ram5 ∣ P z := Ideal.dvd_iff_le.mpr ((pmem_iff z).mp hr)
  rw [he] at hd
  rcases ram_prime.dvd_or_dvd hd with h|h
  · exact .inr ⟨A,B,aux h ha he,hb,hc,hn,hn',he⟩
  have he' := he.trans (mul_comm ..)
  exact .inr ⟨B,A,aux h hb he',ha,hc.symm,hn',hn,he'⟩

theorem even_two_tests {z : D5} (hr : z ∈ ram5) (B : ℕ) :
    (∀ f : PowerSeries D5, constantCoeff f = z → Within f B) ↔
      Within (line z 5) B ∧ Within (line z ⟨0,1⟩) B := by
  refine ⟨fun h => ⟨h _ (by simp [line]),h _ (by simp [line])⟩,?_⟩
  have ht (c : D5) : Within (line z c) B ↔ ZeroOption z c ∨ ShortPair z B := by
    rw [within_iff]
    simp [line,coeff_C]
  rw [ht,ht]
  rintro ⟨h5,hw⟩ f hf
  rw [within_iff,hf]
  by_cases hb : ShortPair z B
  · exact .inr hb
  have h5' := h5.resolve_right hb
  have hw' := hw.resolve_right hb
  have hz : z ≠ 0 := by
    intro hh
    rw [hh,zero_option_zero] at h5'
    exact (by decide : ¬ ((5:D5) = -2 ∨ (5:D5)=0 ∨ (5:D5)=2)) h5'
  left
  apply (uniform_zero_iff hz).mpr
  have hlim := ram_limit hz h5' hw'
  refine ⟨?_,hlim⟩
  rcases hlim with hn|⟨k,hk,_,he⟩
  · exact order_one_slim hr hn ((zero_option_iff hz).mp h5').1
  exact .inl ⟨_,ram_prime,k,hk,he⟩

private lemma linked24 : Linked (⟨2,2⟩ : D5) := by
  have aux (a : D5) (ha : a ∣ (⟨2,2⟩:D5)) (hu : ¬ IsUnit a) : a ∈ ram5 := by
    have h : measure5.N a ∣ 24 := by
      change measure5.N a ∣ measure5.N (⟨2,2⟩:D5)
      obtain ⟨b,hb⟩ := ha
      rw [hb,measure5.prod]
      exact dvd_mul_right ..
    have h2 : 2 ∣ measure5.N a := by
      have hle := Nat.le_of_dvd (by decide : 0 < 24) h
      have h3 := (measure5.square a).2
      rw [measure5.unit] at hu
      generalize measure5.N a = n at hle h3 hu h ⊢
      interval_cases n <;> norm_num at *
    rw [Ramified.at_two ram_max ((ram_mem _).mpr (by decide)),Ramified.deep_one]
    change 2 ∣ a.norm.natAbs at h2
    omega
  refine ⟨fun h => (by decide : measure5.N (⟨2,2⟩:D5) ≠ 1) ((measure5.unit _).mp h),?_⟩
  rintro a b ha hb ⟨u,v,he⟩
  by_contra! hh
  apply ram_max.ne_top
  apply ram5.eq_top_of_isUnit_mem _ isUnit_one
  rw [← he]
  exact ram5.add_mem (ram5.mul_mem_left _ (aux _ ha hh.1)) (ram5.mul_mem_left _ (aux _ hb hh.2))

private lemma order24 : AtOrder ram5 (⟨2,2⟩:D5) 3 := by
  have := ded5
  have h := ram_first (⟨1,1⟩:D5) ((ram_mem _).mpr (by decide)) rfl
  exact ram_two.prod ram_prime h

private lemma order32 : P (32:D5) = ram5^10 := by
  rw [show (10:ℕ) = 2*5 by decide,pow_mul,ram_square,show (32:D5)=2^5 by decide]
  exact (Ideal.span_singleton_pow ..).symm

private lemma not_all32 : ¬ ∀ c, ZeroOption 32 c := by
  intro h
  have hi := ram_pure order32
  rcases ((uniform_zero_iff (by decide : (32:D5) ≠ 0)).mp h).2 with hn|⟨k,_,hk,he⟩
  · exact hn (Ideal.pow_le_pow_right (by decide : 2 ≤ 10) hi.1)
  have := hi.unique (ram_pure he)
  omega

private lemma not_all24 : ¬ ∀ c, ZeroOption (⟨2,2⟩:D5) c := by
  intro h
  have hn := (uniform_zero_iff (by decide : (⟨2,2⟩:D5) ≠ 0)).mp h
  rcases hn.2 with hm|⟨k,_,_,he⟩
  · exact hm (Ideal.pow_le_pow_right (by decide : 2 ≤ 3) order24.1)
  have hk := order24.unique (ram_pure he)
  have he' := ram_even (k:=k) (by rw [← he];exact (Submodule.isPrincipal_iff _).mpr ⟨_,rfl⟩)
  omega

private lemma pass24_of_fail32 {c : D5} (h : ¬ ZeroOption 32 c) :
    ZeroOption (⟨2,2⟩:D5) c := by
  have := ded5
  have hbad : ForbiddenCut 32 (c-1) := by
    by_contra hh
    exact h ((zero_option_iff (by decide)).mpr
      ⟨.inl ⟨_,ram_prime,10,by decide,order32⟩,.inl hh⟩)
  have hu : c-1 ∈ ram5^2 := by
    obtain ⟨I,i,k,hm,hi,_,hz,hu,hp⟩ := hbad
    have he := same_support ram_max hm order32 (Ideal.pow_le_self (by omega : k ≠ 0) hz.1)
    subst I
    have hk := hz.unique (ram_pure order32)
    have hi2 : 2 ≤ i := by
      rcases hp with hp|hp <;> have := ram_even hp <;> omega
    exact Ideal.pow_le_pow_right hi2 hu.1
  refine (zero_option_iff (by decide)).mpr
    ⟨(block_shape twoClasses5 (by decide)).mp linked24.block,.inl ?_⟩
  rintro ⟨I,i,k,hm,hi,hi',hz,hu',_⟩
  have he := linked24.thin (fun I _ => squares5 I) ram5 I
    ⟨ram_max,Ideal.pow_le_pow_right (by decide : 2 ≤ 3) order24.1⟩
    ⟨hm,Ideal.pow_le_pow_right (by omega : 2 ≤ k) hz.1⟩
  subst I
  have hk := hz.unique order24
  exact hu'.2 (Ideal.pow_le_pow_right (by omega : i+1 ≤ 2) hu)

theorem no_single_test (c : D5) :
    ∃ z : D5, z ∈ ram5 ∧ Within (line z c) 0 ∧
      ¬ ∀ f : PowerSeries D5, constantCoeff f = z → Within f 0 := by
  have aux {z : D5} (h : ¬ ∀ u, ZeroOption z u) (h' : ZeroOption z c) :
      Within (line z c) 0 ∧ ¬ ∀ f : PowerSeries D5, constantCoeff f = z → Within f 0 := by
    constructor
    · rw [zero_bound]
      simpa [line,coeff_C] using h'
    intro hall
    apply h
    intro u
    simpa [line,coeff_C] using (zero_bound _).mp (hall (line z u) (by simp [line]))
  by_cases h : ZeroOption 32 c
  · exact ⟨32,(ram_mem _).mpr (by decide),aux not_all32 h⟩
  exact ⟨⟨2,2⟩,(ram_mem _).mpr (by decide),aux not_all24 (pass24_of_fail32 h)⟩
end SeriesLift.Double
