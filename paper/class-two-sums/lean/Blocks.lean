import SeriesArithmetic

/-! Whole-ideal tests for D5. There is no primitivity assumption on the coordinates. -/
noncomputable section
namespace SeriesLift.Double
open Plane PowerSeries
variable {R : Type} [CommRing R] {I J A B : Ideal R} {x : R}

def TwoClasses (S : Type) [CommRing S] :=
  ∀ K L : Ideal S, ¬ K.IsPrincipal → ¬ L.IsPrincipal → (K*L).IsPrincipal

private lemma reduced5 (K : Ideal A5) (h : ¬ K.IsPrincipal) :
    ∃ z w : A5, z ≠ 0 ∧ P z * K = P w * Plane.J (-5) 0 2 1 := by
  have := domA5
  have hk : K ≠ ⊥ := by
    intro he
    apply h
    rw [he]
    exact (Submodule.isPrincipal_iff _).mpr ⟨0,by simp⟩
  obtain ⟨z,N,hz,hr⟩ := reduce hk (by decide)
  obtain ⟨D,t,u,hD,_,hB,he⟩ := hr.position
  rw [J_mod (-5) 0 D u] at he
  have h2 : D ≤ 2 := by nlinarith
  have ht : Plane.J (-5) 0 D (u%D) ≠ ⊤ := by
    intro htop
    apply h
    apply down hz
    rw [he,htop,Ideal.mul_top]
    exact (Submodule.isPrincipal_iff _).mpr ⟨_,rfl⟩
  have hl := Int.emod_nonneg u hD.ne'
  have hu := Int.emod_lt_of_pos u hD
  generalize u%D = v at *
  refine ⟨z,t,hz,?_⟩
  interval_cases D
  · exact (ht (by simp [Plane.J,P])).elim
  interval_cases v
  · exact (ht (Ideal.isCoprime_iff_sup_eq.mp
      ((Ideal.isCoprime_span_singleton_iff _ _).mpr ⟨3,⟨0,1⟩,by decide⟩))).elim
  exact he

private lemma classA5 : TwoClasses A5 := by
  have := domA5
  intro K L hK hL
  obtain ⟨z,a,hz,he⟩ := reduced5 K hK
  obtain ⟨w,b,hw,hf⟩ := reduced5 L hL
  apply down (mul_ne_zero hz hw)
  rw [← Pprod,mul_mul_mul_comm,he,hf,mul_mul_mul_comm,Pprod,← sq]
  exact up _ (all5 _)

private lemma map5 {K : Ideal A5} (h : K.IsPrincipal) : (Ideal.map iso5 K).IsPrincipal := by
  obtain ⟨x,hx⟩ := (Submodule.isPrincipal_iff _).mp h
  rw [Ideal.submodule_span_eq] at hx
  rw [hx,Ideal.map_span,Set.image_singleton]
  exact (Submodule.isPrincipal_iff _).mpr ⟨_,rfl⟩

theorem twoClasses5 : TwoClasses D5 := by
  intro K L hK hL
  have back : ∀ H : Ideal D5, ¬ H.IsPrincipal → ¬ (Ideal.comap iso5 H).IsPrincipal := by
    intro H hH h
    have hm := map5 h
    rw [Ideal.map_comap_of_surjective iso5 iso5.surjective] at hm
    exact hH hm
  have hh := map5 (classA5 _ _ (back K hK) (back L hL))
  rw [Ideal.map_mul,Ideal.map_comap_of_surjective iso5 iso5.surjective,
    Ideal.map_comap_of_surjective iso5 iso5.surjective] at hh
  exact hh

def Chunk (K : Ideal R) := ∃ p : Ideal R, Prime p ∧ ∃ k : ℕ, 0 < k ∧ K = p^k

def Shape (K : Ideal R) := Chunk K ∨
  ∃ C D : Ideal R, Chunk C ∧ Chunk D ∧ IsCoprime C D ∧ ¬ C.IsPrincipal ∧
    ¬ D.IsPrincipal ∧ K = C*D

private lemma pnz (hx : x ≠ 0) : P x ≠ 0 := fun h => hx (Ideal.span_singleton_eq_bot.mp h)
private lemma punit : IsUnit (P x) ↔ IsUnit x := Ideal.isUnit_iff.trans Ideal.span_singleton_eq_top
private lemma pgen (x : R) : (P x).IsPrincipal :=
  (Submodule.isPrincipal_iff _).mpr ⟨_,rfl⟩

lemma Chunk.proper (h : Chunk I) : ¬ IsUnit I := by
  obtain ⟨p,hp,k,hk,rfl⟩ := h
  exact fun hu => hp.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self p hk.ne') hu)

variable [IsDedekindDomain R]

private lemma apart (hp : Prime I) (h : ¬ I ∣ J) : IsCoprime I J := by
  apply Ideal.isCoprime_iff_sup_eq.mpr
  by_contra hne
  have he := ((Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero).eq_of_le hne le_sup_left
  exact h (Ideal.dvd_iff_le.mpr (le_sup_right.trans he.ge))

private lemma extract (hn : I ≠ 0) (hu : ¬ IsUnit I) :
    Chunk I ∨ ∃ C D : Ideal R, Chunk C ∧ ¬ IsUnit D ∧ IsCoprime C D ∧ I = C*D := by
  obtain ⟨p,hi,hd⟩ := WfDvdMonoid.exists_irreducible_factor hu hn
  have hp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hi
  have hf := FiniteMultiplicity.of_prime_left hp hn
  obtain ⟨D,he,hnd⟩ := hf.exists_eq_pow_mul_and_not_dvd
  have hc : Chunk (p^multiplicity p I) := ⟨p,hp,_,multiplicity_pos_of_dvd hd hf,rfl⟩
  by_cases h : IsUnit D
  · left
    rw [he,Ideal.isUnit_iff.mp h,Ideal.mul_top]
    exact hc
  exact Or.inr ⟨_,D,hc,h,(apart hp hnd).pow_left,he⟩

private lemma noPrincipal (hx : x ≠ 0) (hb : AtomicBlock x) (hi : ¬ IsUnit I)
    (hj : ¬ IsUnit J) (hc : IsCoprime I J) (he : P x = I*J) : ¬ I.IsPrincipal := by
  intro h
  obtain ⟨a,ha⟩ := (Submodule.isPrincipal_iff _).mp h
  rw [Ideal.submodule_span_eq] at ha
  change I = P a at ha
  subst I
  have hm := Pmem x
  rw [he] at hm
  obtain ⟨b,_,hf⟩ := Ideal.mem_span_singleton_mul.mp hm
  have hna : a ≠ 0 := by
    intro hz
    exact hx (by rw [← hf,hz,zero_mul])
  rw [← hf,← Pprod] at he
  have hj' := mul_left_cancel₀ (pnz hna) he
  subst J
  rcases hb.2 a b hf.symm ((Ideal.isCoprime_span_singleton_iff _ _).mp hc) with h|h
  · exact hi (punit.mpr h)
  exact hj (punit.mpr h)

private lemma forward (h2 : TwoClasses R) (hx : x ≠ 0) (hb : AtomicBlock x) :
    Shape (P x) := by
  rcases extract (pnz hx) (fun h => hb.1 (punit.mp h)) with h|⟨C,D,hc,hd,hcd,he⟩
  · exact Or.inl h
  have hC := noPrincipal hx hb hc.proper hd hcd he
  have hD := noPrincipal hx hb hd hc.proper hcd.symm (he.trans (mul_comm _ _))
  have hn : D ≠ 0 := fun hz => pnz hx (by rw [he,hz,mul_zero])
  rcases extract hn hd with h|⟨E,F,he',hf,hef,hg⟩
  · exact Or.inr ⟨C,D,hc,h,hcd,hC,hD,he⟩
  rw [hg] at hcd he
  have hce := hcd.of_isCoprime_of_dvd_right (dvd_mul_right E F)
  have hcf := hcd.of_isCoprime_of_dvd_right (dvd_mul_left F E)
  have hnC : ∀ H : Ideal R, ¬ IsUnit (C*H) :=
    fun H ht => hc.proper (isUnit_of_dvd_unit (dvd_mul_right C H) ht)
  have hE := noPrincipal hx hb he'.proper (hnC F) (hce.symm.mul_right hef)
    (he.trans (mul_left_comm _ _ _))
  exact (noPrincipal hx hb (hnC E) hf (hcf.mul_left hef) (he.trans (mul_assoc _ _ _).symm)
    (h2 _ _ hC hE)).elim

private lemma assign (ha : Chunk A) (hc : IsCoprime I J) (hd : A ∣ I*J) :
    A ∣ I ∨ A ∣ J := by
  obtain ⟨p,hp,k,hk,rfl⟩ := ha
  by_cases h : p ∣ I
  · have hh : ¬ p ∣ J := fun hd' => hp.not_isUnit (hc.isUnit_of_dvd' h hd')
    exact Or.inl ((apart hp hh).pow_left.dvd_of_dvd_mul_right hd)
  exact Or.inr ((apart hp h).pow_left.dvd_of_dvd_mul_left hd)

private lemma both (hn : I*J ≠ 0) (he : I*J = A*B) (ha : A ∣ I) (hb : B ∣ J) :
    I = A := by
  have hj : J ≠ 0 := right_ne_zero_of_mul hn
  apply le_antisymm (Ideal.dvd_iff_le.mp ha)
  apply Ideal.dvd_iff_le.mp
  apply (mul_dvd_mul_iff_right hj).mp
  rw [he]
  exact mul_dvd_mul_left _ hb

private lemma backward (hx : x ≠ 0) (hs : Shape (P x)) : AtomicBlock x := by
  constructor
  · intro hu
    have ht := punit.mpr hu
    rcases hs with h|⟨_,_,h,_,_,_,_,he⟩
    · exact h.proper ht
    rw [he] at ht
    exact h.proper (isUnit_of_dvd_unit (dvd_mul_right _ _) ht)
  intro a b hab hc
  have hj : IsCoprime (P a) (P b) := (Ideal.isCoprime_span_singleton_iff _ _).mpr hc
  have he : P x = P a * P b := by rw [Pprod,hab]
  have hn := pnz hx
  rw [he] at hs hn
  rw [← punit,← punit (x:=b)]
  rcases hs with h|⟨C,D,hc',hd',hcd,hC,hD,he'⟩
  · rcases assign h hj (dvd_refl _) with ha|hb
    · exact Or.inr (hj.symm.isUnit_of_dvd ((dvd_mul_left _ _).trans ha))
    exact Or.inl (hj.isUnit_of_dvd ((dvd_mul_right _ _).trans hb))
  have dc : C ∣ P a * P b := he'.symm ▸ dvd_mul_right _ _
  have dd : D ∣ P a * P b := he'.symm ▸ dvd_mul_left _ _
  rcases assign hc' hj dc with h1|h1 <;> rcases assign hd' hj dd with h2|h2
  · have hl := hcd.mul_dvd h1 h2
    rw [← he'] at hl
    exact Or.inr (hj.symm.isUnit_of_dvd ((dvd_mul_left _ _).trans hl))
  · exact (hC ((both hn he' h1 h2) ▸ pgen a)).elim
  · exact (hD ((both hn (he'.trans (mul_comm _ _)) h2 h1) ▸ pgen a)).elim
  · have hl := hcd.mul_dvd h1 h2
    rw [← he'] at hl
    exact Or.inl (hj.isUnit_of_dvd ((dvd_mul_right _ _).trans hl))

theorem block_shape (h2 : TwoClasses R) (hx : x ≠ 0) : AtomicBlock x ↔ Shape (P x) :=
  ⟨forward h2 hx,backward hx⟩

def Slim (K : Ideal R) := Chunk K ∨
  ∃ C D : Ideal R, Prime C ∧ Chunk D ∧ IsCoprime C D ∧ ¬ C.IsPrincipal ∧
    ¬ D.IsPrincipal ∧ K = C*D

private lemma mx (h : Prime I) : I.IsMaximal := (Ideal.isPrime_of_prime h).isMaximal h.ne_zero

private lemma repeat_dvd (hi : Twice I x) : I^2 ∣ P x :=
  Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hi.2)

private lemma repeat_prime (hx : x ≠ 0) (hi : Twice I x) : Prime I := by
  apply Ideal.prime_of_isPrime _ hi.1.isPrime
  intro he
  have hm := hi.2
  rw [he,sq,Ideal.bot_mul] at hm
  exact hx hm

private lemma identify (hi : Prime I) (hj : Prime J) {n : ℕ} (hd : I^2 ∣ J^n) : I = J := by
  have h := hi.dvd_of_dvd_pow ((dvd_pow_self I (by decide : 2 ≠ 0)).trans hd)
  exact ((mx hj).eq_of_le (mx hi).ne_top (Ideal.dvd_iff_le.mp h)).symm

private lemma slim_thin (hx : x ≠ 0) (hs : Slim (P x)) : Thin x := by
  suffices ∃ M : Ideal R, ∀ K, Twice K x → K = M by
    obtain ⟨M,hm⟩ := this
    exact fun C D hc hd => (hm C hc).trans (hm D hd).symm
  rcases hs with ⟨p,hp,k,_,he⟩|⟨C,D,hc,⟨p,hp,k,_,hd⟩,hh,_,_,he⟩
  · refine ⟨p,fun K hk => identify (repeat_prime hx hk) hp (n:=k) ?_⟩
    rw [← he]
    exact repeat_dvd hk
  refine ⟨p,?_⟩
  intro K hk
  have h := repeat_prime hx hk
  have hdiv := repeat_dvd hk
  rw [he] at hdiv
  rcases assign ⟨K,h,2,by decide,rfl⟩ hh hdiv with h₁|h₂
  · have heq : K = C := identify h hc (n:=1) (by rwa [pow_one])
    subst C
    rw [sq] at h₁
    have h' : K ∣ (1 : Ideal R) :=
      (mul_dvd_mul_iff_left h.ne_zero).mp (by rwa [mul_one])
    exact (h.not_isUnit (isUnit_of_dvd_one h')).elim
  rw [hd] at h₂
  exact identify h hp h₂

private lemma slim_of_thin (hs : Shape (P x)) (ht : Thin x) : Slim (P x) := by
  rcases hs with h|⟨C,D,hc,hd,hh,hC,hD,he⟩
  · exact Or.inl h
  right
  obtain ⟨p,hp,m,hm,rfl⟩ := hc
  obtain ⟨q,hq,n,hn,rfl⟩ := hd
  by_cases h : m = 1
  · subst m
    rw [pow_one] at hh hC he
    exact ⟨_,_,hp,⟨q,hq,n,hn,rfl⟩,hh,hC,hD,he⟩
  by_cases k : n = 1
  · subst n
    rw [pow_one] at hh hD he
    exact ⟨_,_,hq,⟨p,hp,m,hm,rfl⟩,hh.symm,hD,hC,he.trans (mul_comm _ _)⟩
  have hp' : p^2 ∣ P x := by
    rw [he]
    exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
  have hq' : q^2 ∣ P x := by
    rw [he]
    exact dvd_mul_of_dvd_right (pow_dvd_pow q (by omega)) _
  have h' := ht p q ⟨mx hp,Ideal.dvd_iff_le.mp hp' (Pmem x)⟩
    ⟨mx hq,Ideal.dvd_iff_le.mp hq' (Pmem x)⟩
  subst q
  exact (hp.not_isUnit (hh.isUnit_of_dvd' (dvd_pow_self p hm.ne') (dvd_pow_self p hn.ne'))).elim

theorem linked_slim (h2 : TwoClasses R) (hs : Squares R) (hx : x ≠ 0) :
    Linked x ↔ Slim (P x) := by
  rw [linked_iff hs,block_shape h2 hx]
  refine ⟨fun h => slim_of_thin h.1 h.2,fun h => ⟨?_,slim_thin hx h⟩⟩
  rcases h with h|⟨C,D,hc,hd,hh,hC,hD,he⟩
  · exact Or.inl h
  exact Or.inr ⟨C,D,⟨_,hc,1,by decide,(pow_one C).symm⟩,hd,hh,hC,hD,he⟩

def IdealPair (x : R) := ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ Shape (P a) ∧ Shape (P b) ∧ a+b=x

theorem pair_shape (h2 : TwoClasses R) (x : R) : BaseSum x ↔ IdealPair x := by
  constructor
  · rintro ⟨a,b,ha,hb,hm,hn,he⟩
    exact ⟨_,_,ha,hb,(block_shape h2 ha).mp hm,(block_shape h2 hb).mp hn,he⟩
  rintro ⟨a,b,ha,hb,hm,hn,he⟩
  exact ⟨_,_,ha,hb,(block_shape h2 ha).mpr hm,(block_shape h2 hb).mpr hn,he⟩

theorem whole5 {z : D5} (hz : z ≠ 0) :
    (∀ f : PowerSeries D5, constantCoeff f = z → SeriesSum f) ↔
      IdealPair z ∨ Slim (P z) := by
  have := ded5
  rw [fiber5 hz,Arithmetic,pair_shape twoClasses5,linked_slim twoClasses5 (fun K _ => squares5 K) hz]

def parity5 : D5 →+* ZMod 2 where
  toFun z := z.re + (z.im : ZMod 2)
  map_zero' := by decide
  map_one' := by decide
  map_add' x y := by simp [Zsqrtd.re_add,Zsqrtd.im_add]; ring
  map_mul' x y := by
    simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,Int.cast_add,Int.cast_mul,Int.cast_neg,
      Int.cast_ofNat]
    rw [show -(5 : ZMod 2) = 1 by decide]
    ring

def ram5 : Ideal D5 := RingHom.ker parity5

lemma ram_mem (x : D5) : x ∈ ram5 ↔ parity5 x = 0 := Iff.rfl

lemma ram_prime : Prime ram5 := by
  have := ded5
  apply Ideal.prime_of_isPrime _ (RingHom.ker_isPrime _)
  intro h
  have ht : (2 : D5) ∈ ram5 := (ram_mem _).mpr (by decide)
  change ram5 = ⊥ at h
  rw [h] at ht
  exact (by decide : (2 : D5) ≠ 0) ht

lemma parity_mod (z : D5) : parity5 z = 0 ↔ (z.re + z.im) % 2 = 0 := by
  change (z.re : ZMod 2) + (z.im : ZMod 2) = 0 ↔ _
  rw [← Int.cast_add,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.dvd_iff_emod_eq_zero]
  rfl

lemma ram_square : ram5 ^ 2 = P (2:D5) := by
  have := ded5
  have h2 : (2 : D5) ∈ ram5 := (ram_mem _).mpr (by decide)
  have hi := mx ram_prime
  rw [sq]
  apply le_antisymm
  · apply Ideal.mul_le.mpr
    intro x hx y hy
    have hu := Ramified.deep_mul ((Ramified.at_two hi h2 _).mp hx)
      ((Ramified.at_two hi h2 _).mp hy)
    exact Ideal.mem_span_singleton.mpr (Ramified.factor_two hu)
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  have ha : (⟨1,1⟩ : D5) ∈ ram5 := (ram_mem _).mpr (by decide)
  have hb : (⟨1,-1⟩ : D5) ∈ ram5 := (ram_mem _).mpr (by decide)
  exact (show (⟨1,1⟩ : D5)*⟨1,-1⟩ - 2*2 = 2 by decide) ▸
    (ram5*ram5).sub_mem (Ideal.mul_mem_mul ha hb) (Ideal.mul_mem_mul h2 h2)

lemma ram_nonprincipal : ¬ ram5.IsPrincipal := by
  have := ded5
  intro h
  obtain ⟨z,hz⟩ := (Submodule.isPrincipal_iff _).mp h
  rw [Ideal.submodule_span_eq] at hz
  have he := ram_square
  rw [hz,Ideal.span_singleton_pow] at he
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp he
  have heq := congrArg Zsqrtd.norm hu
  rw [Zsqrtd.norm_mul,(Zsqrtd.norm_eq_one_iff' (by decide) _).mpr u.isUnit,mul_one,
    sq,Zsqrtd.norm_mul,show (2:D5).norm = 4 by decide] at heq
  have hn : z.norm = 2 := by nlinarith [Zsqrtd.norm_nonneg (by decide) z]
  rw [Zsqrtd.norm_def] at hn
  have hi : z.im = 0 := by
    by_contra hne
    have hh : 1 ≤ z.im*z.im := by nlinarith [sq_pos_of_ne_zero hne]
    nlinarith [sq_nonneg z.re]
  rw [hi] at hn
  have hh : -1 ≤ z.re ∧ z.re ≤ 1 := by constructor <;> nlinarith
  obtain ⟨h1,h2⟩ := hh
  interval_cases z.re <;> norm_num at hn

omit [IsDedekindDomain R] in
private lemma even_power (hs : ∀ K : Ideal R, (K^2).IsPrincipal)
    (I : Ideal R) (n : ℕ) : (I^(2*n)).IsPrincipal := by
  obtain ⟨z,hz⟩ := (Submodule.isPrincipal_iff _).mp (hs I)
  rw [Ideal.submodule_span_eq] at hz
  rw [pow_mul,hz,Ideal.span_singleton_pow]
  exact pgen _

omit [IsDedekindDomain R] in
private lemma odd_index (hs : ∀ K : Ideal R, (K^2).IsPrincipal)
    {I : Ideal R} {n : ℕ} (h : ¬ (I^n).IsPrincipal) : ∃ m, n = 2*m+1 := by
  refine ⟨n/2,?_⟩
  by_contra hn
  have he : n = 2*(n/2) := by omega
  exact h (he.symm ▸ even_power hs I (n/2))

private lemma odd_principal (hs : ∀ K : Ideal R, (K^2).IsPrincipal)
    (hp : Prime I) (m : ℕ) : (I^(2*m+1)).IsPrincipal ↔ I.IsPrincipal := by
  obtain ⟨z,hz⟩ := (Submodule.isPrincipal_iff _).mp (even_power hs I m)
  rw [Ideal.submodule_span_eq] at hz
  change I^(2*m) = P z at hz
  have hn : z ≠ 0 := by
    intro hn
    exact pow_ne_zero (2*m) hp.ne_zero (by rw [hz,hn];simp [P])
  rw [pow_succ,hz]
  exact ⟨down hn,up _⟩

def EvenPattern (I : Ideal D5) :=
  (∃ m : ℕ, 0 < m ∧ I = P ((2:D5)^m)) ∨
    ∃ (p : Ideal D5) (m n : ℕ), Prime p ∧ p ≠ ram5 ∧ ¬ p.IsPrincipal ∧
      I = ram5^(2*m+1) * p^(2*n+1)

private lemma ordered5 {K C D : Ideal D5} (h : ram5 ∣ C) (hc : Chunk C) (hd : Chunk D)
    (hh : IsCoprime C D) (hC : ¬ C.IsPrincipal) (hD : ¬ D.IsPrincipal)
    (he : K = C * D) : EvenPattern K := by
  have := ded5
  obtain ⟨p,hp,k,hk,rfl⟩ := hc
  obtain ⟨q,hq,l,hl,rfl⟩ := hd
  have heq : p = ram5 :=
    (mx hp).eq_of_le (mx ram_prime).ne_top (Ideal.dvd_iff_le.mp (ram_prime.dvd_of_dvd_pow h))
  subst p
  have hn : q ≠ ram5 := by
    intro hz
    subst q
    exact ram_prime.not_isUnit (hh.isUnit_of_dvd' h (dvd_pow_self ram5 hl.ne'))
  obtain ⟨m,rfl⟩ := odd_index squares5 hC
  obtain ⟨n,rfl⟩ := odd_index squares5 hD
  exact Or.inr ⟨q,m,n,hq,hn,mt (odd_principal squares5 hq n).mpr hD,he⟩

lemma even_shape {z : D5} (hz : z ∈ ram5) : Shape (P z) ↔ EvenPattern (P z) := by
  have := ded5
  have hd : ram5 ∣ P z := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hz)
  constructor
  · rintro (⟨p,hp,k,hk,he⟩|⟨C,D,hc,hd',hh,hC,hD,he⟩)
    · rw [he] at hd
      have heq : p = ram5 :=
        (mx hp).eq_of_le (mx ram_prime).ne_top (Ideal.dvd_iff_le.mp (ram_prime.dvd_of_dvd_pow hd))
      subst p
      have h : k = 2*(k/2) := by
        by_contra hn
        have h' : k = 2*(k/2)+1 := by omega
        apply ram_nonprincipal
        apply (odd_principal squares5 ram_prime (k/2)).mp
        rw [← h',← he]
        exact pgen z
      refine Or.inl ⟨k/2,by omega,?_⟩
      rw [he,show ram5^k = (ram5^2)^(k/2) by rw [← pow_mul,← h],ram_square]
      exact Ideal.span_singleton_pow _ _
    rw [he] at hd
    rcases ram_prime.dvd_or_dvd hd with h|h
    · exact ordered5 h hc hd' hh hC hD he
    exact ordered5 h hd' hc hh.symm hD hC (he.trans (mul_comm _ _))
  rintro (⟨m,hm,he⟩|⟨p,m,n,hp,hn,hp',he⟩)
  · refine Or.inl ⟨ram5,ram_prime,2*m,by omega,?_⟩
    rw [pow_mul,ram_square,he]
    exact (Ideal.span_singleton_pow _ _).symm
  have h : IsCoprime ram5 p := apart ram_prime (fun hd' =>
    hn ((mx hp).eq_of_le (mx ram_prime).ne_top (Ideal.dvd_iff_le.mp hd')))
  exact Or.inr ⟨_,_,⟨_,ram_prime,_,Nat.succ_pos _,rfl⟩,⟨_,hp,_,Nat.succ_pos _,rfl⟩,
    h.pow_left.pow_right,mt (odd_principal squares5 ram_prime m).mp ram_nonprincipal,
    mt (odd_principal squares5 hp n).mp hp',he⟩

def OddPair (z : D5) :=
  ∃ a b : D5, a ∈ ram5 ∧ b ∉ ram5 ∧ EvenPattern (P a) ∧ Shape (P b) ∧ a+b=z

private lemma even_ne_zero {a : D5} (ha : EvenPattern (P a)) : a ≠ 0 := by
  have := ded5
  intro hz
  subst a
  have hz : P (0:D5) = 0 := by simp [P]
  rcases ha with ⟨m,_,he⟩|⟨p,m,n,hp,_,_,he⟩
  · exact pnz (pow_ne_zero m (by decide : (2:D5) ≠ 0)) (he.symm.trans hz)
  exact (mul_ne_zero (pow_ne_zero _ ram_prime.ne_zero)
    (pow_ne_zero _ hp.ne_zero)) (he.symm.trans hz)

theorem oddPair_iff {z : D5} (hz : z ∉ ram5) : IdealPair z ↔ OddPair z := by
  constructor
  · rintro ⟨a,b,ha,hb,ha',hb',he⟩
    subst z
    have aux : ∀ s t : ZMod 2, s+t ≠ 0 → (s=0 ∧ t≠0) ∨ (t=0 ∧ s≠0) := by decide
    rw [ram_mem,map_add] at hz
    rcases aux _ _ hz with ⟨hm,hn⟩|⟨hm,hn⟩
    · exact ⟨a,b,hm,hn,(even_shape hm).mp ha',hb',rfl⟩
    exact ⟨b,a,hm,hn,(even_shape hm).mp hb',ha',add_comm _ _⟩
  rintro ⟨a,b,ha,hb,ha',hb',he⟩
  exact ⟨a,b,even_ne_zero ha',fun h => hb (h.symm ▸ ram5.zero_mem),
    (even_shape ha).mpr ha',hb',he⟩

def EvenFibers := ∀ z : D5, z ∈ ram5 → ∀ f : PowerSeries D5,
  constantCoeff f = z → SeriesSum f

def OddTest := ∀ z : D5, z ∉ ram5 → OddPair z ∨ Slim (P z)

theorem exact5 : (∀ f : PowerSeries D5, SeriesSum f) ↔ EvenFibers ∧ OddTest := by
  have he : ∀ z : D5, z ∉ ram5 →
      ((∀ f : PowerSeries D5, constantCoeff f = z → SeriesSum f) ↔ OddPair z ∨ Slim (P z)) := by
    intro z hz
    have hn : z ≠ 0 := fun h => hz (h.symm ▸ ram5.zero_mem)
    rw [whole5 hn,oddPair_iff hz]
  constructor
  · intro h
    exact ⟨fun _ _ f _ => h f,fun z hz => (he _ hz).mp (fun f _ => h f)⟩
  rintro ⟨h,k⟩ f
  by_cases hz : constantCoeff f ∈ ram5
  · exact h _ hz f rfl
  exact (he _ hz).mpr (k _ hz) f rfl

theorem constant_and_series5 :
    ((∀ g : PowerSeries D5, Irreducible (constantCoeff g) → Irreducible g) ∧
      (∀ f : PowerSeries D5, SeriesSum f)) ↔ EvenFibers ∧ OddTest :=
  ⟨fun h => exact5.mp h.2, fun h => ⟨fun _ hg => of_irred hg, exact5.mpr h⟩⟩

end SeriesLift.Double
