import Jet

/-! No fixed finite slope list detects all odd fibres even at cost zero. -/
noncomputable section
namespace SeriesLift.Double
open Plane PowerSeries

private lemma np_factor {K : Ideal D5} (hn : ¬ K.IsPrincipal) :
    ∃ p : Ideal D5, Prime p ∧ ¬ p.IsPrincipal ∧ p ∣ K := by
  have := ded5
  induction K using (wellFounded_dvdNotUnit (α:=Ideal D5)).induction with
  | h K ih =>
    have hk : K ≠ 0 := by
      intro he
      apply hn
      rw [he]
      exact (Submodule.isPrincipal_iff _).mpr ⟨0,by simp⟩
    have hu : ¬ IsUnit K := by
      intro h
      apply hn
      rw [Ideal.isUnit_iff.mp h]
      exact (Submodule.isPrincipal_iff _).mpr ⟨1,by simp⟩
    obtain ⟨p,hp,A,he⟩ := WfDvdMonoid.exists_irreducible_factor hu hk
    have hp' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
    by_cases h : p.IsPrincipal
    · have hA : ¬ A.IsPrincipal := by
        intro h'
        apply hn
        obtain ⟨x,hx⟩ := (Submodule.isPrincipal_iff _).mp h
        rw [Ideal.submodule_span_eq] at hx
        rw [he,hx]
        exact up _ h'
      obtain ⟨q,hq,hq',hd⟩ := ih A ⟨right_ne_zero_of_mul (he ▸ hk),p,hp.not_isUnit,
        he.trans (mul_comm ..)⟩ hA
      exact ⟨q,hq,hq',hd.trans ⟨p,he.trans (mul_comm ..)⟩⟩
    exact ⟨p,hp',h,A,he⟩

private lemma pmax {I : Ideal D5} (hp : Prime I) : I.IsMaximal := by
  have := ded5
  exact (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero

/-- Choose a nonprincipal prime away from an arbitrary finite set of places. -/
theorem np_away (S : Finset (Ideal D5)) (hs : ∀ I ∈ S, I.IsMaximal) :
    ∃ p : Ideal D5, Prime p ∧ ¬ p.IsPrincipal ∧ p ≠ ram5 ∧ p ∉ S := by
  classical
  have := ded5
  let T := insert ram5 S
  have ht (J : ↥T) : J.val.IsMaximal := by
    rcases Finset.mem_insert.mp J.property with h|h
    · rw [h];exact pmax ram_prime
    exact hs _ h
  have hcop : Pairwise (Function.onFun IsCoprime (fun J : ↥T => J.val^2)) := by
    intro I J hij
    have := ht I
    have := ht J
    exact (Ideal.isCoprime_of_isMaximal (fun h => hij (Subtype.ext h))).pow
  let r (J : ↥T) : D5 := if J.val = ram5 then ⟨1,1⟩ else 1
  obtain ⟨x,hx⟩ := Ideal.exists_forall_sub_mem_ideal hcop r
  let t : ↥T := ⟨ram5,Finset.mem_insert_self ..⟩
  have hd : x-(⟨1,1⟩:D5) ∈ ram5^2 := by simpa [r,t] using hx t
  have h1 : x ∈ ram5 := by
    have hh : (⟨1,1⟩:D5) ∈ ram5 := (ram_mem _).mpr (by decide)
    simpa using ram5.add_mem (Ideal.pow_le_self (by decide : 2 ≠ 0) hd) hh
  have h2 : x ∉ ram5^2 := by
    intro h
    have hh : (⟨1,1⟩:D5) ∈ ram5^2 := by simpa using (ram5^2).sub_mem h hd
    rw [ram_square] at hh
    obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp hh
    have he := congrArg Zsqrtd.im hy
    change 1 = (2:D5).re*y.im + (2:D5).im*y.re at he
    rw [show (2:D5).re=2 by decide,show (2:D5).im=0 by decide] at he
    omega
  obtain ⟨K,hK⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h1)
  have hn : ¬ K.IsPrincipal := by
    intro hu
    obtain ⟨y,hy⟩ := (Submodule.isPrincipal_iff _).mp hu
    rw [Ideal.submodule_span_eq] at hy
    rw [hy,mul_comm] at hK
    have hy' : y ≠ 0 := by
      intro he
      rw [he] at hK
      have hx0 : x=0 := Ideal.span_singleton_eq_bot.mp (by simpa using hK)
      exact h2 (hx0.symm ▸ (ram5^2).zero_mem)
    exact ram_nonprincipal (down hy' (by rw [P,← hK];exact (Submodule.isPrincipal_iff _).mpr ⟨_,rfl⟩))
  obtain ⟨p,hp,hp',hpK⟩ := np_factor hn
  have hne : p ≠ ram5 := by
    intro he
    subst p
    apply h2
    apply (Ideal.span_singleton_le_iff_mem _).mp
    rw [hK,sq]
    exact Ideal.mul_mono le_rfl (Ideal.dvd_iff_le.mp hpK)
  refine ⟨p,hp,hp',hne,?_⟩
  intro h
  let J : ↥T := ⟨p,Finset.mem_insert_of_mem h⟩
  have hxp : x-1 ∈ p^2 := by simpa [r,J,hne] using hx J
  have hpx : x ∈ p := by
    apply (Ideal.span_singleton_le_iff_mem _).mp
    rw [hK]
    exact Ideal.mul_le_right.trans (Ideal.dvd_iff_le.mp hpK)
  exact (Ideal.isMaximal_iff.mp (pmax hp)).1
    (by simpa using p.sub_mem hpx (Ideal.pow_le_self (by decide : 2 ≠ 0) hxp))

private lemma cube_np {p : Ideal D5} (hp : Prime p) (hn : ¬ p.IsPrincipal) :
    ¬ (p^3).IsPrincipal := by
  have := ded5
  obtain ⟨x,hx⟩ := (Submodule.isPrincipal_iff _).mp (squares5 p)
  rw [Ideal.submodule_span_eq] at hx
  have hx' : x ≠ 0 := by
    intro he
    exact pow_ne_zero 2 hp.ne_zero (by rw [hx,he];simp)
  intro h
  rw [show (3:ℕ)=2+1 by decide,pow_succ,hx] at h
  exact hn (down hx' h)

private lemma cubic_pair {p q : Ideal D5} (hp : Prime p) (hq : Prime q) (hne : p ≠ q)
    (hnp : ¬ p.IsPrincipal) (hnq : ¬ q.IsPrincipal) :
    ∃ z : D5, P z=p^3*q^3 ∧ AtomicBlock z ∧ ¬ ∀ f : PowerSeries D5,
      constantCoeff f=z → Within f 0 := by
  have := ded5
  have := pmax hp
  have := pmax hq
  have hp' := cube_np hp hnp
  have hq' := cube_np hq hnq
  obtain ⟨z,hz⟩ := (Submodule.isPrincipal_iff _).mp (twoClasses5 _ _ hp' hq')
  rw [Ideal.submodule_span_eq] at hz
  have he : P z=p^3*q^3 := hz.symm
  have h0 : z ≠ 0 := by
    intro h
    exact mul_ne_zero (pow_ne_zero 3 hp.ne_zero) (pow_ne_zero 3 hq.ne_zero) (by rw [hz,h];simp)
  refine ⟨z,he,(block_shape twoClasses5 h0).mpr (.inr ⟨p^3,q^3,
    ⟨p,hp,3,by decide,rfl⟩,⟨q,hq,3,by decide,rfl⟩,
    (Ideal.isCoprime_of_isMaximal hne).pow,hp',hq',he⟩),?_⟩
  intro h
  have hu : ∀ c, ZeroOption z c := by
    intro c
    simpa [line,coeff_C] using (zero_bound _).mp (h (line z c) (by simp [line]))
  have hs : Squares D5 := fun K _ => squares5 K
  have ht := ((linked_slim twoClasses5 hs h0).mpr (necessary_slim h0 hu)).thin hs
  apply hne
  refine ht p q ⟨pmax hp,?_⟩ ⟨pmax hq,?_⟩
  · rw [← Ideal.span_singleton_le_iff_mem,← hz]
    exact Ideal.mul_le_left.trans (Ideal.pow_le_pow_right (by decide))
  rw [← Ideal.span_singleton_le_iff_mem,← hz]
  exact Ideal.mul_le_right.trans (Ideal.pow_le_pow_right (by decide))

/-- No finite slope list detects zero cost over all odd fibres. -/
theorem no_finite_odd_tests (S : Finset D5) :
    ∃ z : D5, z ∉ ram5 ∧ (∀ c ∈ S, Within (line z c) 0) ∧
      ¬ ∀ f : PowerSeries D5, constantCoeff f = z → Within f 0 := by
  classical
  have := ded5
  have := finite5
  let s (c : D5) := if c=1 then (-1:D5) else 1
  let u (c : D5) := c-s c
  have hu (c : D5) : u c ≠ 0 := by
    by_cases hc : c=1
    · subst c
      change (1:D5)- -1 ≠ 0
      decide
    simp [u,s,hc,sub_eq_zero]
  let A := ∏ c ∈ S, u c
  have hA : A ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun c _ => hu c)
  have hfin : Set.Finite {I : Ideal D5 | I.IsMaximal ∧ A ∈ I} := finite_over hA
  let T := hfin.toFinset
  have hT (I : Ideal D5) : I ∈ T ↔ I.IsMaximal ∧ A ∈ I := hfin.mem_toFinset
  have hm (I : Ideal D5) (hi : I ∈ T) := ((hT I).mp hi).1
  obtain ⟨p,hp,hp',hrp,hpT⟩ := np_away T hm
  have hm' (I : Ideal D5) (hi : I ∈ insert p T) : I.IsMaximal := by
    rcases Finset.mem_insert.mp hi with rfl|h
    · exact pmax hp
    exact hm I h
  obtain ⟨q,hq,hq',hrq,hqT⟩ := np_away (insert p T) hm'
  have hne : p ≠ q := fun he => hqT (by rw [he];simp)
  obtain ⟨z,he,hz,hfail⟩ := cubic_pair hp hq hne hp' hq'
  have loc (I : Ideal D5) (hi : I.IsMaximal) (h : z ∈ I) : p = I ∨ q = I := by
    have hh : p^3*q^3 ≤ I := he ▸ ((Ideal.span_singleton_le_iff_mem _).mpr h : P z ≤ I)
    have hh' : I ≠ ⊥ := by
      intro h0
      exact mul_ne_zero (pow_ne_zero 3 hp.ne_zero) (pow_ne_zero 3 hq.ne_zero)
        (bot_unique (h0 ▸ hh))
    have hpi := Ideal.prime_of_isPrime hh' hi.isPrime
    rcases hpi.dvd_or_dvd (Ideal.dvd_iff_le.mpr hh) with h|h
    · exact .inl ((pmax hp).eq_of_le hi.ne_top (Ideal.dvd_iff_le.mp (hpi.dvd_of_dvd_pow h)))
    exact .inr ((pmax hq).eq_of_le hi.ne_top (Ideal.dvd_iff_le.mp (hpi.dvd_of_dvd_pow h)))
  refine ⟨z,fun h => (loc ram5 (pmax ram_prime) h).elim hrp hrq,?_,hfail⟩
  intro c hc
  have hcop : IsCoprime z (u c) := by
    apply coprime_all
    intro I hi h hu'
    obtain ⟨b,hb⟩ := Finset.dvd_prod_of_mem u hc
    have hAI : A ∈ I := by unfold A;rw [hb];exact I.mul_mem_right _ hu'
    have hiT := (hT I).mpr ⟨hi,hAI⟩
    rcases loc I hi h with rfl|rfl
    · exact hpT hiT
    exact hqT (Finset.mem_insert_of_mem hiT)
  rw [zero_bound]
  have hs : s c=1 ∨ s c= -1 := by unfold s;split <;> simp
  have hir : Irreducible (line z (u c)) :=
    block_sufficient (by simpa [line] using hz) (by simpa [line,coeff_C] using hcop)
  suffices ZeroOption z c by simpa [line,coeff_C] using this
  exact ⟨s c,hs,_,hir,by simp [line],by simp [line,u]⟩
end SeriesLift.Double
