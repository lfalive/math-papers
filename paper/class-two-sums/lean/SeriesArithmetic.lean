import Mathlib
open PowerSeries
noncomputable section
namespace SeriesLift

variable {R : Type} [CommRing R]

def AtomicBlock (a : R) : Prop :=
  ¬ IsUnit a ∧ ∀ x y : R, a = x*y → IsCoprime x y → IsUnit x ∨ IsUnit y

def SplitAt (f : PowerSeries R) (a b : R) : Prop :=
  ∃ g h : PowerSeries R, Irreducible g ∧ Irreducible h ∧ g + h = f ∧
    constantCoeff g = a ∧ constantCoeff h = b

lemma solve_series (D k : PowerSeries R) (hD : constantCoeff D = 0) :
    ∃ T : PowerSeries R, constantCoeff T = 0 ∧ T + k*T^2 = D := by
  let W := -k * D
  have hw : HasSubst W := HasSubst.of_constantCoeff_zero (by
    change constantCoeff W = 0
    simp [W,hD])
  let S := PowerSeries.map (Nat.castRingHom R) catalanSeries
  have hs : S^2 * X + 1 = S := by
    simpa only [S,map_add,map_mul,map_pow,map_X,map_one] using
      congrArg (PowerSeries.map (Nat.castRingHom R)) catalanSeries_sq_mul_X_add_one
  let A : PowerSeries R := subst W S
  have ha : A^2 * W + 1 = A := by
    have he := congrArg (substAlgHom (R:=R) hw) hs
    rw [map_add,map_one,map_mul,map_pow,coe_substAlgHom] at he
    change A^2 * subst W (X : PowerSeries R) + 1 = A at he
    rwa [subst_X hw] at he
  refine ⟨D*A,by simp [hD],?_⟩
  unfold W at ha
  linear_combination -D*ha

theorem lift_factor {f : PowerSeries R} {a b : R} (he : constantCoeff f = a*b)
    (hc : IsCoprime a b) :
    ∃ g h : PowerSeries R, f = g*h ∧ constantCoeff g = a ∧ constantCoeff h = b := by
  obtain ⟨u,v,h⟩ := hc
  obtain ⟨T,hT,ht⟩ := solve_series (f - C (a*b)) (C u*C v) (by simp [he])
  refine ⟨C a + C v*T,C b+C u*T,?_,by simp [hT],by simp [hT]⟩
  have hz := congrArg (C (R:=R)) h
  rw [map_mul] at ht
  simp only [map_add,map_mul,map_one] at hz
  linear_combination -ht - T*hz

lemma block_needed {f : PowerSeries R} (hf : Irreducible f) : AtomicBlock (constantCoeff f) := by
  refine ⟨fun h => hf.not_isUnit (isUnit_iff_constantCoeff.mpr h),?_⟩
  intro x y he hc
  obtain ⟨g,h,hfg,hg,hh⟩ := lift_factor he hc
  simpa only [isUnit_iff_constantCoeff,hg,hh] using hf.isUnit_or_isUnit hfg

theorem block_sufficient {f : PowerSeries R} (h0 : AtomicBlock (constantCoeff f))
    (h1 : IsCoprime (constantCoeff f) (coeff 1 f)) : Irreducible f := by
  refine ⟨fun h => h0.1 (isUnit_iff_constantCoeff.mp h),?_⟩
  intro x y he
  rw [isUnit_iff_constantCoeff,isUnit_iff_constantCoeff]
  apply h0.2 _ _ (by rw [he,map_mul])
  obtain ⟨u,v,h⟩ := h1
  rw [he,map_mul,coeff_one_mul] at h
  refine ⟨u*constantCoeff y + v*coeff 1 y,v*coeff 1 x,?_⟩
  convert h using 1
  ring

theorem block_iff (a : R) :
    AtomicBlock a ↔ ∃ f : PowerSeries R, constantCoeff f = a ∧ Irreducible f := by
  constructor
  · intro h
    refine ⟨C a + X,by simp,block_sufficient (by simpa using h) ?_⟩
    simpa [coeff_C] using (isCoprime_one_right (x:=a))
  · rintro ⟨f,rfl,h⟩
    exact block_needed h

lemma necessary {f : PowerSeries R} {a b : R} (h : SplitAt f a b) :
    AtomicBlock a ∧ AtomicBlock b ∧ a+b = constantCoeff f := by
  obtain ⟨x,y,hx,hy,rfl,rfl,rfl⟩ := h
  exact ⟨block_needed hx,block_needed hy,(map_add _ _ _).symm⟩

lemma sufficient {f : PowerSeries R} {a b u : R} (ha : AtomicBlock a) (hb : AtomicBlock b)
    (he : a+b = constantCoeff f) (hu : IsCoprime a u) (hv : IsCoprime b (coeff 1 f-u)) :
    SplitAt f a b := by
  let g := C a + C u*X
  have hg : constantCoeff g = a := by simp [g]
  have hg' : coeff 1 g = u := by simp [g,coeff_C]
  have hh : constantCoeff (f-g) = b := by rw [map_sub,hg,← he]; ring
  refine ⟨g,f-g,block_sufficient (by rwa [hg]) (by rwa [hg,hg']),
    block_sufficient (by rwa [hh]) ?_,by abel,hg,hh⟩
  rwa [hh,map_sub,hg']

lemma coprime_all {x y : R}
    (h : ∀ I : Ideal R, I.IsMaximal → x ∈ I → y ∉ I) : IsCoprime x y := by
  rw [← Ideal.isCoprime_span_singleton_iff,Ideal.isCoprime_iff_sup_eq]
  by_contra hm
  obtain ⟨I,hi,hle⟩ := Ideal.exists_le_maximal _ hm
  rcases sup_le_iff.mp hle with ⟨hx,hy⟩
  exact h I hi ((Ideal.span_singleton_le_iff_mem _).mp hx)
    ((Ideal.span_singleton_le_iff_mem _).mp hy)

lemma finite_over [Ring.HasFiniteQuotients R] {a : R} (ha : a ≠ 0) :
    Finite {I : Ideal R // I.IsMaximal ∧ a ∈ I} := by
  let J : Ideal R := Ideal.span {a}
  have hJ : J ≠ ⊥ := fun h => ha (Ideal.span_singleton_eq_bot.mp h)
  let : Finite (R ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient hJ
  apply Finite.of_injective (fun I => Ideal.map (Ideal.Quotient.mk J) I.val)
  intro I K hi
  have hi' := congrArg (Ideal.comap (Ideal.Quotient.mk J)) hi
  have h₁ : J ≤ I := (Ideal.span_singleton_le_iff_mem _).mpr I.2.2
  have h₂ : J ≤ K := (Ideal.span_singleton_le_iff_mem _).mpr K.2.2
  exact Subtype.ext (by rwa [Ideal.comap_map_mk h₁,Ideal.comap_map_mk h₂] at hi')

def ChooseResidue (a b c : R) : Prop :=
  ∀ I : Ideal R, I.IsMaximal → a ∈ I → b ∈ I → ∃ x : R, x ∉ I ∧ c-x ∉ I

lemma avoid_linear [Ring.HasFiniteQuotients R] {a b c : R} (hab : a*b ≠ 0)
    (h : ChooseResidue a b c) : ∃ u : R, IsCoprime a u ∧ IsCoprime b (c-u) := by
  classical
  let S := {I : Ideal R // I.IsMaximal ∧ a*b ∈ I}
  let : Finite S := finite_over hab
  have hp : Pairwise (Function.onFun IsCoprime (fun I : S => I.val)) := by
    intro I J hij
    have := I.property.1
    have := J.property.1
    exact Ideal.isCoprime_of_isMaximal (fun h => hij (Subtype.ext h))
  have hr (I : S) : ∃ x : R, (a ∈ I.val → x ∉ I.val) ∧ (b ∈ I.val → c-x ∉ I.val) := by
    have h1 := (Ideal.isMaximal_iff.mp I.property.1).1
    by_cases ha : a ∈ I.val
    · by_cases hb : b ∈ I.val
      · obtain ⟨x,hx,hx'⟩ := h _ I.property.1 ha hb
        exact ⟨x,fun _ => hx,fun _ => hx'⟩
      exact ⟨1,fun _ => h1,by simp [hb]⟩
    exact ⟨c-1,by simp [ha],fun _ => by simpa using h1⟩
  choose r hr using hr
  obtain ⟨u,hu⟩ := Ideal.exists_forall_sub_mem_ideal hp r
  refine ⟨u,coprime_all ?_,coprime_all ?_⟩
  · intro I hI ha hu'
    let J : S := ⟨I,hI,Ideal.mul_mem_right b I ha⟩
    apply (hr J).1 ha
    simpa using I.sub_mem hu' (hu J)
  · intro I hI hb hu'
    let J : S := ⟨I,hI,Ideal.mul_mem_left I a hb⟩
    apply (hr J).2 hb
    simpa using I.add_mem hu' (hu J)

theorem split_iff_local [Ring.HasFiniteQuotients R] (f : PowerSeries R) {a b : R}
    (hab : a*b ≠ 0) (h : ChooseResidue a b (coeff 1 f)) :
    SplitAt f a b ↔ AtomicBlock a ∧ AtomicBlock b ∧ a+b = constantCoeff f := by
  refine ⟨necessary,?_⟩
  rintro ⟨h₁,h₂,h₃⟩
  obtain ⟨u,hu,hv⟩ := avoid_linear hab h
  exact sufficient h₁ h₂ h₃ hu hv

abbrev D35 := QuadraticAlgebra ℤ (-9) 1
abbrev D5 := Zsqrtd (-5)

lemma domain35 : IsDomain D35 := by
  apply QuadraticAlgebra.Int.isDomain_iff.mpr
  rintro ⟨x,h⟩
  have he : (-35:ℤ) = x*x := h
  nlinarith [sq_nonneg x]

lemma by_two {I : Ideal R} (hi : I.IsMaximal) (c : R)
    (h : (2:R) ∈ I → c-1 ∈ I → ∃ x : R, x ∉ I ∧ c-x ∉ I) :
    ∃ x : R, x ∉ I ∧ c-x ∉ I := by
  have ho := (Ideal.isMaximal_iff.mp hi).1
  by_cases h1 : c-1 ∈ I
  · by_cases h2 : c-(-1) ∈ I
    · apply h _ h1
      convert I.sub_mem h2 h1 using 1
      ring
    exact ⟨-1,by simpa using ho,h2⟩
  exact ⟨1,ho,h1⟩

lemma avoid35 (a b c : D35) : ChooseResidue a b c := by
  intro I hi _ _
  refine by_two hi c ?_
  intro ht hc
  let ω : D35 := QuadraticAlgebra.omega
  have h : ω*(ω-1) = -9 := by decide
  have hn : ω*(ω-1) ∉ I := by
    intro hm
    rw [h] at hm
    apply (Ideal.isMaximal_iff.mp hi).1
    convert I.add_mem (I.mul_mem_left 5 ht) hm using 1
    ring
  refine ⟨ω,fun hω => hn (I.mul_mem_right _ hω),fun hω => hn (I.mul_mem_left _ ?_)⟩
  convert I.sub_mem hc hω using 1
  ring

theorem split35 (f : PowerSeries D35) {a b : D35} (ha : a ≠ 0) (hb : b ≠ 0) :
    SplitAt f a b ↔ AtomicBlock a ∧ AtomicBlock b ∧ a+b = constantCoeff f := by
  have := domain35
  have : Ring.HasFiniteQuotients D35 := .of_module_finite ℤ D35
  exact split_iff_local f (mul_ne_zero ha hb) (avoid35 _ _ _)

lemma domain5 : IsDomain D5 := by
  have : NoZeroDivisors D5 := by
    constructor
    intro x y he
    have h := congrArg Zsqrtd.norm he
    rw [Zsqrtd.norm_mul,Zsqrtd.norm_zero,mul_eq_zero,
      Zsqrtd.norm_eq_zero_iff (by decide),Zsqrtd.norm_eq_zero_iff (by decide)] at h
    exact h
  exact NoZeroDivisors.to_isDomain _

lemma finite5 : Ring.HasFiniteQuotients D5 := by
  have := domain5
  let f : ℤ × ℤ →+ D5 := ⟨⟨fun p => ⟨p.1,p.2⟩,rfl⟩,fun _ _ => rfl⟩
  have : Module.Finite ℤ D5 := Module.Finite.of_surjective f.toIntLinearMap
    (fun x => ⟨(x.re,x.im),rfl⟩)
  exact .of_module_finite ℤ D5

namespace Ramified

def depth (x : D5) := padicValInt 2 x.norm
def deep (k : ℕ) (x : D5) := (2:ℤ)^k ∣ x.norm

lemma deep_iff {n : ℕ} {x : D5} : deep n x ↔ x = 0 ∨ n ≤ depth x := by
  simpa only [deep, depth, Nat.cast_ofNat,Zsqrtd.norm_eq_zero_iff (by decide : (-5:ℤ) < 0)] using
    padicValInt_dvd_iff (p:=2) n x.norm

lemma depth_mul {x y : D5} (hx : x ≠ 0) (hy : y ≠ 0) :
    depth (x*y) = depth x + depth y := by
  rw [depth,Zsqrtd.norm_mul]
  exact padicValInt.mul (mt (Zsqrtd.norm_eq_zero_iff (by decide) x).mp hx)
    (mt (Zsqrtd.norm_eq_zero_iff (by decide) y).mp hy)

lemma deep_zero (k : ℕ) : deep k 0 := deep_iff.mpr (Or.inl rfl)

lemma deep_one {x : D5} : deep 1 x ↔ 2 ∣ x.norm := by simp [deep]

lemma deep_mul {n m : ℕ} {x y : D5} (hx : deep n x) (hy : deep m y) :
    deep (n+m) (x*y) := by
  unfold deep
  rw [Zsqrtd.norm_mul,pow_add]
  exact mul_dvd_mul hx hy

lemma deep_of_mul {x y : D5} (hx : deep 1 x) : deep 1 (x*y) := by
  exact deep_mul (m:=0) hx (by simp [deep])

lemma deep_two {k : ℕ} {x : D5} : deep (k+2) (2*x) ↔ deep k x := by
  unfold deep
  rw [Zsqrtd.norm_mul,show (2:D5).norm = 4 by decide,add_comm k,pow_add]
  exact mul_dvd_mul_iff_left (by norm_num : (2:ℤ)^2 ≠ 0)

lemma sqmod (z : ℤ) : z*z % 4 = z % 2 := by
  have he : z = 2*(z/2) ∨ z = 2*(z/2)+1 := by omega
  generalize z/2 = t at he
  rcases he with h|h <;> rw [h] <;> ring_nf <;> omega

lemma norm_mod (x : D5) : x.norm % 4 = x.re % 2 + x.im % 2 := by
  rw [Zsqrtd.norm_def,show x.re*x.re - -5*x.im*x.im =
    x.re*x.re + 5*(x.im*x.im) by ring]
  have hx := sqmod x.re
  have hy := sqmod x.im
  omega

lemma factor_two {x : D5} (h : deep 2 x) : ∃ y : D5, x = 2*y := by
  change (4:ℤ) ∣ x.norm at h
  have hm := norm_mod x
  refine ⟨⟨x.re/2,x.im/2⟩,?_⟩
  apply Zsqrtd.ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul] <;> omega

lemma deep_sub {x y : D5} (n : ℕ) (hx : deep n x) (hy : deep n y) : deep n (x-y) := by
  induction n using Nat.twoStepInduction generalizing x y with
  | zero => simp [deep]
  | one =>
    rw [deep_one] at hx hy ⊢
    have h₁ := norm_mod x
    have h₂ := norm_mod y
    have h₃ := norm_mod (x-y)
    simp only [Zsqrtd.re_sub,Zsqrtd.im_sub] at h₃
    omega
  | more n ih _ =>
    obtain ⟨u,rfl⟩ := factor_two ((pow_dvd_pow 2 (by omega : 2 ≤ n+2)).trans hx)
    obtain ⟨v,rfl⟩ := factor_two ((pow_dvd_pow 2 (by omega : 2 ≤ n+2)).trans hy)
    rw [← mul_sub, deep_two]
    exact ih (deep_two.mp hx) (deep_two.mp hy)

lemma deep_add {x y : D5} (n : ℕ) (hx : deep n x) (hy : deep n y) : deep n (x+y) := by
  simpa using deep_sub n hx (deep_sub n (deep_zero n) hy)

lemma deep_sum {ι : Type} (s : Finset ι) (f : ι → D5) (n : ℕ)
    (h : ∀ i ∈ s, deep n (f i)) : deep n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using deep_zero n
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact deep_add n (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

open Finset
open Finset.HasAntidiagonal

def wt (f : PowerSeries D5) (i : ℕ) := depth (coeff i f) + i

structure First (f : PowerSeries D5) (i : ℕ) : Prop where
  nz : coeff i f ≠ 0
  best : ∀ k : ℕ, coeff k f ≠ 0 → wt f i ≤ wt f k
  last : ∀ k : ℕ, coeff k f ≠ 0 → wt f k ≤ wt f i → k ≤ i

lemma first_exists {f : PowerSeries D5} (hf : constantCoeff f ≠ 0) : ∃ i, First f i := by
  classical
  let A := (range (wt f 0+1)).filter fun k => coeff k f ≠ 0
  have h0 : 0 ∈ A := by simp [A,coeff_zero_eq_constantCoeff,hf]
  obtain ⟨m,hm,hmin⟩ := exists_min_image A (wt f) ⟨0,h0⟩
  let B := A.filter fun k => wt f k = wt f m
  obtain ⟨i,hi,hmax⟩ := exists_max_image B id ⟨m,by simp [B,hm]⟩
  have hia := (mem_filter.mp hi).1
  have hie := (mem_filter.mp hi).2
  have hi0 : wt f i ≤ wt f 0 := hie.trans_le (hmin 0 h0)
  have hA (k : ℕ) (hk : coeff k f ≠ 0) (hle : wt f k ≤ wt f i) : k ∈ A := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_,hk⟩
    have : k ≤ wt f k := Nat.le_add_left _ _
    omega
  refine ⟨i,(mem_filter.mp hia).2,?_,?_⟩
  · intro k hk
    by_contra! hh
    exact hh.not_ge (hie.trans_le (hmin k (hA k hk hh.le)))
  intro k hk hle
  have h := hA k hk hle
  exact hmax k (mem_filter.mpr ⟨h,le_antisymm (hle.trans hie.le) (hmin k h)⟩)

lemma First.bound {f : PowerSeries D5} {i : ℕ} (hf : constantCoeff f ≠ 0) (hi : First f i) :
    depth (coeff i f)+i ≤ depth (constantCoeff f) := by
  have h := hi.best 0 (by rwa [coeff_zero_eq_constantCoeff])
  simpa [wt,coeff_zero_eq_constantCoeff] using h

lemma First.rigid {f : PowerSeries D5} {k : ℕ} (hi : First f 0)
    (he : deep 1 (constantCoeff f)) (hk : k ≤ depth (constantCoeff f)) :
    deep 1 (coeff k f) := by
  by_cases h : coeff k f = 0
  · exact deep_iff.mpr (.inl h)
  by_cases hk0 : k = 0
  · rwa [hk0,coeff_zero_eq_constantCoeff]
  have hw : ¬ wt f k ≤ wt f 0 := fun hle => hk0 (Nat.eq_zero_of_le_zero (hi.last k h hle))
  simp only [wt,coeff_zero_eq_constantCoeff] at hw
  exact deep_iff.mpr (.inr (by omega))

lemma first_mul {f g : PowerSeries D5} {i j : ℕ} (hi : First f i) (hj : First g j) :
    ¬ deep (depth (coeff i f) + depth (coeff j g) + 1) (coeff (i+j) (f*g)) := by
  have := domain5
  let n := depth (coeff i f) + depth (coeff j g) + 1
  let fn (p : ℕ × ℕ) := coeff p.1 f * coeff p.2 g
  let s := Finset.HasAntidiagonal.antidiagonal (i+j)
  have hm : (i,j) ∈ s := Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  have ho : deep n (∑ p ∈ s.erase (i,j), fn p) := by
    apply deep_sum
    rintro ⟨k,l⟩ hkl
    obtain ⟨hne,hs⟩ := mem_erase.mp hkl
    have he : k+l=i+j := Finset.HasAntidiagonal.mem_antidiagonal.mp hs
    change deep n (coeff k f*coeff l g)
    by_cases hk : coeff k f = 0
    · rw [hk,zero_mul]; exact deep_zero _
    by_cases hl : coeff l g = 0
    · rw [hl,mul_zero]; exact deep_zero _
    rw [deep_iff,depth_mul hk hl]
    right
    have hb := hi.best k hk
    have hc := hj.best l hl
    have hd := hi.last k hk
    have he' := hj.last l hl
    simp only [wt] at hb hc hd he'
    simp only [ne_eq,Prod.mk.injEq] at hne
    unfold n
    omega
  intro h
  rw [coeff_mul] at h
  have he := deep_sub n h ho
  change deep n ((∑ p ∈ s, fn p) - ∑ p ∈ s.erase (i,j), fn p) at he
  rw [sum_erase_eq_sub hm,sub_sub_cancel] at he
  change deep n (coeff i f*coeff j g) at he
  rw [deep_iff,depth_mul hi.nz hj.nz] at he
  exact (Nat.not_succ_le_self _) (he.resolve_left (mul_ne_zero hi.nz hj.nz))

theorem one_edge {f g : PowerSeries D5} {b : D5} (hb : b ≠ 0)
    (h0 : constantCoeff (f*g) = b)
    (hlow : ∀ i : ℕ, 0 < i → i ≤ depth b → deep (depth b) (coeff i (f*g)))
    (htop : ¬ deep 1 (coeff (depth b+1) (f*g))) :
    ¬ (deep 1 (constantCoeff f) ∧ deep 1 (constantCoeff g)) := by
  rintro ⟨hf,hg⟩
  rw [map_mul] at h0
  have hf0 : constantCoeff f ≠ 0 := left_ne_zero_of_mul (h0 ▸ hb : constantCoeff f * constantCoeff g ≠ 0)
  have hg0 : constantCoeff g ≠ 0 := right_ne_zero_of_mul (h0 ▸ hb : constantCoeff f * constantCoeff g ≠ 0)
  have hd : depth b = depth (constantCoeff f) + depth (constantCoeff g) := by
    rw [← h0,depth_mul hf0 hg0]
  obtain ⟨i,hi⟩ := first_exists hf0
  obtain ⟨j,hj⟩ := first_exists hg0
  have hbi := hi.bound hf0
  have hbj := hj.bound hg0
  have hs : i+j = 0 := by
    by_contra! h
    have hu := hlow (i+j) (by omega) (by omega)
    apply first_mul hi hj
    exact (pow_dvd_pow 2 (by omega : depth (coeff i f) + depth (coeff j g) + 1 ≤ depth b)).trans hu
  have hi0 : i = 0 := by omega
  have hj0 : j = 0 := by omega
  subst i j
  apply htop
  rw [coeff_mul]
  apply deep_sum
  rintro ⟨k,l⟩ hkl
  have he : k+l=depth b+1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
  change deep 1 (coeff k f * coeff l g)
  by_cases h : k ≤ depth (constantCoeff f)
  · exact deep_of_mul (hi.rigid hf h)
  rw [mul_comm]
  exact deep_of_mul (hj.rigid hg (by omega))

def spike (b u : D5) : PowerSeries D5 := C b + C u * X + X^(depth b+1)

lemma spike_zero (b u : D5) : constantCoeff (spike b u) = b := by simp [spike]

lemma spike_linear {b u : D5} (hd : 0 < depth b) : coeff 1 (spike b u) = u := by
  simp [spike,coeff_C,coeff_X_pow,hd.ne']

lemma spike_edge {b u : D5} (hb : b ≠ 0) (hd : 0 < depth b) (hu : deep (depth b) u)
    {f g : PowerSeries D5} (he : spike b u = f*g) :
    ¬ (deep 1 (constantCoeff f) ∧ deep 1 (constantCoeff g)) := by
  apply one_edge hb (by rw [← he,spike_zero])
  · intro i hi hi'
    rw [← he]
    by_cases hi1 : i = 1
    · rwa [hi1,spike_linear hd]
    have ht : i ≠ depth b+1 := by omega
    simpa only [spike,map_add,coeff_C,coeff_C_mul,coeff_X_pow,coeff_X,ite_eq_right hi.ne',
      ite_eq_right hi1,ite_eq_right ht,mul_zero,add_zero] using deep_zero (depth b)
  · rw [← he]
    simp [spike,coeff_C,coeff_X_pow,hd.ne',deep,Zsqrtd.norm_one]

lemma at_two {I : Ideal D5} (hi : I.IsMaximal) (ht : (2:D5) ∈ I) (x : D5) :
    x ∈ I ↔ deep 1 x := by
  rw [deep_one]
  constructor
  · intro hx
    have hm : (x.norm : D5) ∈ I := by
      rw [Zsqrtd.norm_eq_mul_conj]
      exact I.mul_mem_right _ hx
    by_contra h
    have he : x.norm = 2*(x.norm/2)+1 := by omega
    apply (Ideal.isMaximal_iff.mp hi).1
    have hc := congrArg (fun n : ℤ => (n:D5)) he
    simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one] at hc
    rw [hc] at hm
    simpa using I.sub_mem hm (I.mul_mem_right ((x.norm/2:ℤ):D5) ht)
  · rintro ⟨t,ht'⟩
    have hm : (x.norm : D5) ∈ I := by
      rw [ht',Int.cast_mul,Int.cast_ofNat]
      exact I.mul_mem_right _ ht
    have hw : x-star x = 2*(⟨0,x.im⟩:D5) := by
      apply Zsqrtd.ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul]
      ring
    apply hi.isPrime.mem_of_pow_mem 2
    have h : x-star x ∈ I := hw ▸ I.mul_mem_right _ ht
    rw [Zsqrtd.norm_eq_mul_conj] at hm
    convert I.add_mem (I.mul_mem_left x h) hm using 1
    ring

lemma spike_irred {b u : D5} (hb : b ≠ 0) (hd : 0 < depth b) (hu : deep (depth b) u)
    (ha : AtomicBlock b) (hv : ∀ I : Ideal D5, I.IsMaximal → b ∈ I → (2:D5) ∉ I → u ∉ I) :
    Irreducible (spike b u) := by
  refine ⟨fun h => ha.1 (by simpa only [spike_zero] using isUnit_iff_constantCoeff.mp h),?_⟩
  intro f g he
  rw [isUnit_iff_constantCoeff,isUnit_iff_constantCoeff]
  have hc : b = constantCoeff f*constantCoeff g := by
    rw [← map_mul,← he,spike_zero]
  apply ha.2 _ _ hc
  apply coprime_all
  intro I hi hf hg
  by_cases ht : (2:D5) ∈ I
  · exact spike_edge hb hd hu he ⟨(at_two hi ht _).mp hf,(at_two hi ht _).mp hg⟩
  apply hv I hi (by rw [hc]; exact I.mul_mem_left _ hg) ht
  rw [← spike_linear (u:=u) hd,he,coeff_one_mul]
  exact I.add_mem (I.mul_mem_left _ hg) (I.mul_mem_left _ hf)

lemma choose_deep {a b c : D5} (hab : a*b ≠ 0) (hc : ¬ deep 1 c) :
    ∃ u : D5, deep (depth b) u ∧ IsCoprime a (c-u) ∧
      ∀ I : Ideal D5, I.IsMaximal → b ∈ I → (2:D5) ∉ I → u ∉ I := by
  classical
  have := finite5
  let S := {I : Ideal D5 // I.IsMaximal ∧ a*b ∈ I}
  have : Finite S := finite_over hab
  let k := (2:D5)^(depth b)
  have hp : Pairwise (Function.onFun IsCoprime (fun I : S => I.val)) := by
    intro I J hij
    have := I.property.1
    have := J.property.1
    exact Ideal.isCoprime_of_isMaximal (fun h => hij (Subtype.ext h))
  have hr (I : S) : ∃ x : D5, c-k*x ∉ I.val ∧ ((2:D5) ∉ I.val → x ∉ I.val) := by
    have hi := I.property.1
    have h1 := (Ideal.isMaximal_iff.mp hi).1
    by_cases ht : (2:D5) ∈ I.val
    · exact ⟨0,by simpa using mt (at_two hi ht c).mp hc,fun h => (h ht).elim⟩
    by_cases hm : c-k ∈ I.val
    · refine ⟨-1,?_,fun _ => by simpa using h1⟩
      intro h
      have hn : k ∉ I.val := mt (hi.isPrime.mem_of_pow_mem _) ht
      apply hi.isPrime.mul_notMem ht hn
      convert I.val.sub_mem h hm using 1
      ring
    exact ⟨1,by simpa using hm,fun _ => h1⟩
  choose r hr using hr
  obtain ⟨u,hu⟩ := Ideal.exists_forall_sub_mem_ideal hp r
  refine ⟨k*u,?_,coprime_all ?_,?_⟩
  · unfold deep k
    rw [Zsqrtd.norm_mul]
    have hh (n : ℕ) : ((2:D5)^n).norm = (4:ℤ)^n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ,Zsqrtd.norm_mul,ih,show (2:D5).norm = 4 by decide,pow_succ]
    rw [hh]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by decide : (2:ℤ) ∣ 4) _) _
  · intro I hi ha hw
    let J : S := ⟨I,hi,I.mul_mem_right b ha⟩
    apply (hr J).1
    convert I.add_mem hw (I.mul_mem_left k (hu J)) using 1
    ring
  · intro I hi hb ht
    let J : S := ⟨I,hi,I.mul_mem_left a hb⟩
    apply hi.isPrime.mul_notMem (mt (hi.isPrime.mem_of_pow_mem _) ht)
    intro h
    apply (hr J).2 ht
    simpa using I.sub_mem h (hu J)

theorem lift5 (f : PowerSeries D5) {a b : D5} (ha : a ≠ 0) (hb : b ≠ 0)
    (h₁ : AtomicBlock a) (h₂ : AtomicBlock b) (he : a+b = constantCoeff f) : SplitAt f a b := by
  have := domain5
  have := finite5
  have hab := mul_ne_zero ha hb
  by_cases h : ChooseResidue a b (coeff 1 f)
  · exact (split_iff_local _ hab h).mpr ⟨h₁,h₂,he⟩
  have h2 : deep 1 b ∧ ¬ deep 1 (coeff 1 f) := by
    by_contra hh
    apply h
    intro I hi _ hb'
    apply by_two hi
    intro ht hc
    exfalso
    apply hh
    refine ⟨(at_two hi ht _).mp hb',?_⟩
    intro hd
    have he' := (at_two hi ht _).mpr hd
    apply (Ideal.isMaximal_iff.mp hi).1
    simpa using I.sub_mem he' hc
  have hd : 0 < depth b := (deep_iff.mp h2.1).resolve_left hb
  obtain ⟨u,hu,hv,hw⟩ := choose_deep hab h2.2
  have hcc : constantCoeff (f-spike b u) = a := by rw [map_sub,spike_zero,← he]; ring
  exact ⟨f-spike b u,spike b u,block_sufficient (by rwa [hcc])
    (by rwa [hcc,map_sub,spike_linear hd]),spike_irred hb hd hu h₂ hw,
    sub_add_cancel _ _,hcc,spike_zero _ _⟩

end Ramified

theorem split5 (f : PowerSeries D5) {a b : D5} (ha : a ≠ 0) (hb : b ≠ 0) :
    SplitAt f a b ↔ AtomicBlock a ∧ AtomicBlock b ∧ a+b = constantCoeff f :=
  ⟨necessary,fun h => Ramified.lift5 f ha hb h.1 h.2.1 h.2.2⟩

def BaseSum (x : R) := ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ AtomicBlock a ∧ AtomicBlock b ∧ a+b = x
def SeriesSum (f : PowerSeries R) :=
  ∃ g h : PowerSeries R, Irreducible g ∧ Irreducible h ∧ g+h = f

theorem of_base5 (f : PowerSeries D5) (h : BaseSum (constantCoeff f)) : SeriesSum f := by
  obtain ⟨a,b,ha,hb,hh⟩ := h
  obtain ⟨g,k,hg,hk,he,_⟩ := (split5 f ha hb).mpr hh
  exact ⟨g,k,hg,hk,he⟩

theorem of_base35 (f : PowerSeries D35) (h : BaseSum (constantCoeff f)) : SeriesSum f := by
  obtain ⟨a,b,ha,hb,hh⟩ := h
  obtain ⟨g,k,hg,hk,he,_⟩ := (split35 f ha hb).mpr hh
  exact ⟨g,k,hg,hk,he⟩

def NonzeroLift (A : Type) [CommRing A] :=
  ∀ f : PowerSeries A, BaseSum (constantCoeff f) → SeriesSum f

lemma zero_const_iff [IsDomain R] {f : PowerSeries R} (hf : constantCoeff f = 0) :
    Irreducible f ↔ IsUnit (coeff 1 f) := by
  obtain ⟨g,hg⟩ := X_dvd_iff.mpr hf
  rw [hg,coeff_one_mul,coeff_one_X,constantCoeff_X,one_mul,mul_zero,add_zero]
  constructor
  · intro h
    exact isUnit_iff_constantCoeff.mp
      ((h.isUnit_or_isUnit rfl).resolve_left prime_X.not_isUnit)
  · intro h
    obtain ⟨u,hu⟩ := isUnit_iff_constantCoeff.mpr h
    exact (Associated.irreducible_iff (show Associated X (X*g) from
      ⟨u,by rw [hu]⟩)).mp prime_X.irreducible

lemma transfer_zero [IsDomain R] {f g h : PowerSeries R} (hg : Irreducible g)
    (hh : Irreducible h) (he : constantCoeff f = constantCoeff g + constantCoeff h)
    (hl : coeff 1 f = coeff 1 g + coeff 1 h) (hz : constantCoeff g = 0) :
    SeriesSum f := by
  refine ⟨f-h,h,?_,hh,sub_add_cancel _ _⟩
  rw [zero_const_iff (by rw [map_sub,he,add_sub_cancel_right,hz]),
    map_sub,hl,add_sub_cancel_right]
  exact (zero_const_iff hz).mp hg

lemma transfer [IsDomain R] (h : NonzeroLift R) {f k : PowerSeries R}
    (he : constantCoeff f = constantCoeff k) (hl : coeff 1 f = coeff 1 k) (hk : SeriesSum k) :
    SeriesSum f := by
  obtain ⟨g,b,hg,hb,rfl⟩ := hk
  rw [map_add] at he hl
  by_cases h₁ : constantCoeff g = 0
  · exact transfer_zero hg hb he hl h₁
  by_cases h₂ : constantCoeff b = 0
  · exact transfer_zero hb hg (he.trans (add_comm ..)) (hl.trans (add_comm ..)) h₂
  exact h f ⟨_,_,h₁,h₂,block_needed hg,block_needed hb,he.symm⟩

def line (a u : R) : PowerSeries R := C a + C u*X

lemma cutoff [IsDomain R] (h : NonzeroLift R) (f : PowerSeries R) :
    SeriesSum f ↔ SeriesSum (line (constantCoeff f) (coeff 1 f)) := by
  have h0 : constantCoeff (line (constantCoeff f) (coeff 1 f)) = constantCoeff f := by simp [line]
  have h1 : coeff 1 (line (constantCoeff f) (coeff 1 f)) = coeff 1 f := by simp [line,coeff_C]
  exact ⟨transfer h h0 h1,transfer h h0.symm h1.symm⟩

theorem linear5 : (∀ f : PowerSeries D5, SeriesSum f) ↔ ∀ a u : D5, SeriesSum (line a u) := by
  have := domain5
  exact ⟨fun h a u => h _,fun h f => (cutoff of_base5 f).mpr (h _ _)⟩

theorem linear35 : (∀ f : PowerSeries D35, SeriesSum f) ↔ ∀ a u : D35, SeriesSum (line a u) := by
  have := domain35
  exact ⟨fun h a u => h _,fun h f => (cutoff of_base35 f).mpr (h _ _)⟩

theorem need_base {f : PowerSeries R} (h : SeriesSum f) (hc : ¬ AtomicBlock (constantCoeff f)) :
    BaseSum (constantCoeff f) := by
  obtain ⟨g,k,hg,hk,rfl⟩ := h
  rw [map_add] at hc ⊢
  refine ⟨_,_,?_,?_,block_needed hg,block_needed hk,rfl⟩
  · intro he; exact hc (by rw [he,zero_add];exact block_needed hk)
  intro he; exact hc (by rw [he,add_zero];exact block_needed hg)

structure Measure (A : Type) [CommRing A] where
  N : A → ℕ
  prod : ∀ x y : A, N (x*y) = N x*N y
  zero : N 0 = 0
  unit : ∀ x : A, IsUnit x ↔ N x = 1
  square : ∀ x : A, N x % 5 ≠ 2 ∧ N x % 5 ≠ 3

lemma sq5 (a r : ℤ) (ha : 0 ≤ a) (he : (4*a-r*r) % 5 = 0) :
    a.natAbs % 5 ≠ 2 ∧ a.natAbs % 5 ≠ 3 := by
  have hr : r*r % 5 = 0 ∨ r*r % 5 = 1 ∨ r*r % 5 = 4 := by
    rw [Int.mul_emod]
    have h0 : 0 ≤ r % 5 := by omega
    have h1 : r % 5 < 5 := by omega
    interval_cases r % 5 <;> norm_num
  omega

def measure5 : Measure D5 where
  N x := x.norm.natAbs
  prod x y := by rw [Zsqrtd.norm_mul,Int.natAbs_mul]
  zero := rfl
  unit x := by
    rw [← Zsqrtd.norm_eq_one_iff' (by decide)]
    have h := Zsqrtd.norm_nonneg (by decide) x
    omega
  square x := by
    apply sq5 _ (2*x.re) (Zsqrtd.norm_nonneg (by decide) _)
    rw [Zsqrtd.norm_def,show 4*(x.re*x.re- -5*x.im*x.im)-2*x.re*(2*x.re) =
      5*(4*x.im^2) by ring]
    simp

lemma pos35 (x : D35) : 0 ≤ QuadraticAlgebra.norm x := by
  rw [QuadraticAlgebra.norm_def]
  nlinarith [sq_nonneg (2*x.re+x.im),sq_nonneg x.im]

def measure35 : Measure D35 where
  N x := (QuadraticAlgebra.norm x).natAbs
  prod x y := by rw [map_mul,Int.natAbs_mul]
  zero := rfl
  unit x := by rw [QuadraticAlgebra.isUnit_iff_norm_isUnit,Int.isUnit_iff]; omega
  square x := by
    apply sq5 _ (2*x.re+x.im) (pos35 x)
    rw [QuadraticAlgebra.norm_def,show 4*(x.re*x.re+1*x.re*x.im- -9*x.im*x.im)-
      (2*x.re+x.im)*(2*x.re+x.im) = 5*(7*x.im^2) by ring]
    simp

def Pass (n : ℕ) := n.Prime ∨
    ((n.minFac % 5 = 2 ∨ n.minFac % 5 = 3) ∧ (n/n.minFac).Prime)

instance (n : ℕ) : Decidable (Pass n) := by unfold Pass; infer_instance

lemma pair_test {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (he : p*q = a*b)
    (ha : a ≠ p) (hb : b ≠ p) : a = 1 ∨ b = 1 := by
  have hd : p ∣ a*b := he ▸ dvd_mul_right p q
  rcases hp.dvd_mul.mp hd with h|h
  · obtain ⟨s,rfl⟩ := h
    rw [mul_assoc] at he
    have hq' := Nat.mul_left_cancel hp.pos he
    rcases hq.eq_one_or_self_of_dvd s ⟨b,hq'⟩ with hs|hs
    · exact (ha (by rw [hs,mul_one])).elim
    right
    rw [hs] at hq'
    exact Nat.mul_left_cancel hq.pos (by rw [mul_one]; exact hq'.symm)
  obtain ⟨s,rfl⟩ := h
  rw [mul_left_comm] at he
  have hq' := Nat.mul_left_cancel hp.pos he
  rcases hq.eq_one_or_self_of_dvd s ⟨a,by rw [mul_comm];exact hq'⟩ with hs|hs
  · exact (hb (by rw [hs,mul_one])).elim
  left
  rw [hs,mul_comm] at hq'
  exact Nat.mul_left_cancel hq.pos (by rw [mul_one]; exact hq'.symm)

lemma Measure.atom (M : Measure R) {x : R} (h : Pass (M.N x)) : x ≠ 0 ∧ AtomicBlock x := by
  have h₀ : M.N x ≠ 0 := by
    rintro he
    rw [he] at h
    simp [Pass,Nat.not_prime_zero] at h
  have h₁ : M.N x ≠ 1 := by
    rintro he
    rw [he] at h
    simp [Pass,Nat.not_prime_one] at h
  refine ⟨fun he => h₀ (he ▸ M.zero),mt (M.unit x).mp h₁,?_⟩
  intro a b he _
  rw [M.unit,M.unit]
  have he' : M.N x = M.N a * M.N b := by rw [he,M.prod]
  rcases h with h|⟨hm,hp⟩
  · rcases h.eq_one_or_self_of_dvd (M.N a) ⟨M.N b,he'⟩ with ha|ha
    · exact .inl ha
    right
    rw [ha] at he'
    exact Nat.mul_left_cancel h.pos (by rw [mul_one]; exact he'.symm)
  have hne (z : R) : M.N z ≠ (M.N x).minFac := by
    have h := M.square z
    omega
  exact pair_test (Nat.minFac_prime h₁) hp
    ((Nat.mul_div_cancel' (Nat.minFac_dvd _)).trans he') (hne a) (hne b)

lemma Measure.pair (M : Measure R) {x y : R}
    (hx : Pass (M.N x)) (hy : Pass (M.N y)) : BaseSum (x+y) := by
  obtain ⟨h₁,h₂⟩ := M.atom hx
  obtain ⟨h₃,h₄⟩ := M.atom hy
  exact ⟨x,y,h₁,h₃,h₂,h₄,rfl⟩

lemma prime_axis {x : R} {p : ℤ} (hp : Prime p) (hd : x ∣ (p:R))
    (h : ∀ y : R, ∃ s t : ℤ, y = s + (t:R)*x)
    (I J : Ideal R) (hi : I.IsMaximal) (_hj : J.IsMaximal) (hx : x ∈ I) (hx' : x ∈ J) :
    I ≤ J := by
  intro y hy
  obtain ⟨s,t,rfl⟩ := h y
  have hs : (s:R) ∈ I := by simpa using I.sub_mem hy (I.mul_mem_left (t:R) hx)
  have hd' : p ∣ s := by
    by_contra hn
    obtain ⟨u,v,hv⟩ := (hp.coprime_iff_not_dvd.mpr hn).map (Int.castRingHom R)
    apply (Ideal.isMaximal_iff.mp hi).1
    rw [← hv]
    exact I.add_mem (I.mul_mem_left _ (I.mem_of_dvd hd hx)) (I.mul_mem_left _ hs)
  exact J.add_mem (J.mem_of_dvd (map_dvd (Int.castRingHom R) hd') (J.mem_of_dvd hd hx'))
    (J.mul_mem_left _ hx')

lemma power_block [IsDomain R] {x : R} (hx : x ≠ 0) (hu : ¬ IsUnit x)
    (h : ∀ I J : Ideal R, I.IsMaximal → J.IsMaximal → x ∈ I → x ∈ J → I ≤ J)
    {k : ℕ} (hk : 0 < k) : x^k ≠ 0 ∧ AtomicBlock (x^k) := by
  refine ⟨pow_ne_zero k hx,mt (isUnit_pow_iff hk.ne').mp hu,?_⟩
  intro a b he hc
  by_contra! hn
  obtain ⟨I,hi,hle⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp hn.1)
  obtain ⟨J,hj,hle'⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp hn.2)
  have ha : a ∈ I := (Ideal.span_singleton_le_iff_mem _).mp hle
  have hb : b ∈ J := (Ideal.span_singleton_le_iff_mem _).mp hle'
  have hai : x ∈ I := hi.isPrime.mem_of_pow_mem k (he ▸ I.mul_mem_right b ha)
  have hbj : x ∈ J := hj.isPrime.mem_of_pow_mem k (he ▸ J.mul_mem_left a hb)
  obtain ⟨s,t,hst⟩ := hc
  apply (Ideal.isMaximal_iff.mp hj).1
  rw [← hst]
  exact J.add_mem (J.mul_mem_left _ (h I J hi hj hai hbj ha)) (J.mul_mem_left _ hb)

def ax5 (n : ℤ) : D5 := ⟨n,1⟩
def ax35 (n : ℤ) : D35 := ⟨n,1⟩

theorem ax5_block {n : ℤ} (h : Prime (ax5 n).norm) {k : ℕ} (hk : 0 < k) :
    ax5 n ^ k ≠ 0 ∧ AtomicBlock (ax5 n ^ k) := by
  have := domain5
  have hn := measure5.atom (x:=ax5 n) (Or.inl (Int.prime_iff_natAbs_prime.mp h))
  apply power_block hn.1 hn.2.1 _ hk
  apply prime_axis h (by rw [Zsqrtd.norm_eq_mul_conj]; exact dvd_mul_right _ _)
  intro y
  refine ⟨y.re-y.im*n,y.im,?_⟩
  apply Zsqrtd.ext <;> simp [ax5,Zsqrtd.re_mul,Zsqrtd.im_mul]

theorem ax35_block {n : ℤ} (h : Prime (QuadraticAlgebra.norm (ax35 n))) {k : ℕ} (hk : 0 < k) :
    ax35 n ^ k ≠ 0 ∧ AtomicBlock (ax35 n ^ k) := by
  have := domain35
  have hn := measure35.atom (x:=ax35 n) (Or.inl (Int.prime_iff_natAbs_prime.mp h))
  apply power_block hn.1 hn.2.1 _ hk
  apply prime_axis h
  · refine ⟨⟨n+1,-1⟩,?_⟩
    apply QuadraticAlgebra.ext
    · change n*n+1*n*1 - -9*1*1 = n*(n+1) + -9*1*(-1)
      ring
    · change (0:ℤ) = n*(-1)+1*(n+1)+1*1*(-1)
      ring
  · intro y
    refine ⟨y.re-y.im*n,y.im,?_⟩
    apply QuadraticAlgebra.ext <;> simp [ax35]

lemma powers {x y : R} (h : x ≠ 0 ∧ AtomicBlock x) (k : y ≠ 0 ∧ AtomicBlock y) :
    BaseSum (x+y) := ⟨x,y,h.1,k.1,h.2,k.2,rfl⟩

theorem powers5 {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (f : PowerSeries D5)
    (h : constantCoeff f = (⟨0,1⟩:D5)^m + (⟨6,1⟩:D5)^n) : SeriesSum f := by
  apply of_base5
  rw [h]
  exact powers (ax5_block (n:=0) (by rw [Int.prime_iff_natAbs_prime];decide) hm)
    (ax5_block (n:=6) (by rw [Int.prime_iff_natAbs_prime];decide) hn)

theorem powers35 {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (f : PowerSeries D35)
    (h : constantCoeff f = (⟨1,1⟩:D35)^m + (⟨4,1⟩:D35)^n) : SeriesSum f := by
  apply of_base35
  rw [h]
  exact powers (ax35_block (n:=1) (by rw [Int.prime_iff_natAbs_prime];decide) hm)
    (ax35_block (n:=4) (by rw [Int.prime_iff_natAbs_prime];decide) hn)

namespace Grid

def threshold (n : ℕ) : ℕ := if n < 4 then 1 else if n < 16 then 3 else
  if n < 256 then 15 else 255

def quick (n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (n < (threshold n+1)^2) &&
    (n.gcd (threshold n).factorial == 1)

lemma quickPrime {n : ℕ} (h : quick n = true) : n.Prime := by
  simp only [quick,Bool.and_eq_true,decide_eq_true_iff,beq_iff_eq] at h
  obtain ⟨⟨ha,hb⟩,hc⟩ := h
  have hd := (Nat.coprime_factorial_iff (n:=threshold n) (m:=n) (by omega)).mp hc
  by_contra hn
  have hu := Nat.minFac_sq_le_self (by omega) hn
  have hv : (threshold n+1)^2 ≤ n.minFac^2 := by gcongr; omega
  omega

def valid (n p : ℕ) := if p = 1 then quick n else
  (p % 5 == 2 || p % 5 == 3) && quick p && quick (n/p) && (p*(n/p) == n)

lemma valid_atom (M : Measure R) (z : R) {p : ℕ} (h : valid (M.N z) p = true) :
    z ≠ 0 ∧ AtomicBlock z := by
  unfold valid at h
  split at h
  · exact M.atom (.inl (quickPrime h))
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨hm,hp⟩,hq⟩,he⟩ := h
  have hp' := quickPrime hp
  have hq' := quickPrime hq
  have hn : 1 < M.N z := by nlinarith [hp'.one_lt,hq'.one_lt]
  refine ⟨fun hz => ?_,fun hu => ?_,?_⟩
  · rw [hz,M.zero] at hn
    omega
  · exact hn.ne' ((M.unit z).mp hu)
  intro a b hab _
  have hne (y : R) : M.N y ≠ p := by have := M.square y; omega
  rw [M.unit,M.unit]
  exact pair_test hp' hq' (he.trans (by rw [hab,M.prod])) (hne a) (hne b)

def idx (i : ℕ) := i % 65536
def dx (i : ℕ) : ℤ := ((idx i % 256 : ℕ) : ℤ) - 64
def dy (i : ℕ) : ℤ := ((idx i / 256 : ℕ) : ℤ) - 64

def tags (M : Measure R) (z : ℤ → ℤ → R) (s : List ℕ) : Bool :=
  s.all fun i => (idx i % 256 < 128 : Bool) && valid (M.N (z (dx i) (dy i))) (i / 65536)

def bits (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | i::s => (base <<< idx i) ||| bits base s

def square (s : List ℕ) := bits (bits 1 s) s

lemma bit_mem {base k : ℕ} {s : List ℕ} (h : (bits base s).testBit k = true) :
    ∃ i ∈ s, ∃ r, base.testBit r = true ∧ k = idx i+r := by
  induction s with
  | nil => simp [bits] at h
  | cons i s ih =>
    rw [bits,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_iff] at h
      exact ⟨i,by simp,k-idx i,h.2,by omega⟩
    obtain ⟨j,hj,r,hh,he⟩ := ih h
    exact ⟨j,List.mem_cons_of_mem i hj,r,hh,he⟩

lemma hit_pair {k : ℕ} {s : List ℕ} (h : (square s).testBit k = true) :
    ∃ i ∈ s, ∃ j ∈ s, k = idx i+idx j := by
  obtain ⟨i,hi,r,hr,he⟩ := bit_mem h
  obtain ⟨j,hj,t,ht,he'⟩ := bit_mem hr
  have ht' : (2^0:ℕ).testBit t = true := ht
  rw [Nat.testBit_two_pow,decide_eq_true_iff] at ht'
  exact ⟨i,hi,j,hj,by omega⟩

def rect (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (2^w-1) ||| (rect w n <<< 256)

lemma rect_mem {i j w n : ℕ} (hi : i < w) (hj : j < n) :
    (rect w n).testBit (i+256*j) = true := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [rect,Nat.testBit_or,Bool.or_eq_true]
    cases j with
    | zero => exact .inl (by simpa [Nat.testBit_two_pow_sub_one])
    | succ j =>
      right
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_iff]
      refine ⟨by omega,?_⟩
      rw [show i+256*(j+1)-256 = i+256*j by omega]
      exact ih (by omega)

def target (B : ℕ) := rect (2*B+1) (2*B+1) <<< (257*(128-B))

def covered (B : ℕ) (s : List ℕ) : Bool := (square s &&& target B) == target B

lemma from_hit {B : ℕ} {s : List ℕ} (hc : covered B s = true) (hb : B ≤ 128)
    (x y : ℤ) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    ∃ i ∈ s, ∃ j ∈ s, (↑(idx i) : ℤ) + idx j = x + 128 + 256*(y+128) := by
  rw [abs_le] at hx hy
  let k := (x + 128 + 256*(y+128)).toNat
  have hp : (target B).testBit k = true := by
    rw [target,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_iff]
    unfold k
    refine ⟨by omega,?_⟩
    rw [show (x+128+256*(y+128)).toNat-257*(128-B) = (x+B).toNat+256*(y+B).toNat by omega]
    exact rect_mem (by omega) (by omega)
  rw [covered,beq_iff_eq] at hc
  have hh := congrArg (fun z : ℕ => z.testBit k) hc
  simp only [Nat.testBit_and,hp,Bool.and_true] at hh
  obtain ⟨i,hi,j,hj,he⟩ := hit_pair hh
  unfold k at he
  exact ⟨i,hi,j,hj,by omega⟩

lemma grid_cover (M : Measure R) (z : ℤ → ℤ → R)
    (add : ∀ x y x' y', z x y + z x' y' = z (x+x') (y+y'))
    {B : ℕ} {s : List ℕ} (hv : tags M z s = true) (hc : covered B s = true) (hb : B ≤ 127)
    (x y : ℤ) (hx : |x| ≤ B) (hy : |y| ≤ B) : BaseSum (z x y) := by
  obtain ⟨i,hi,j,hj,he⟩ := from_hit hc (by omega) x y hx hy
  unfold tags at hv
  have h₁ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hv i hi)
  have h₂ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hv j hj)
  have h := powers (valid_atom M _ h₁.2) (valid_atom M _ h₂.2)
  rw [add] at h
  have hxi := of_decide_eq_true h₁.1
  have hxj := of_decide_eq_true h₂.1
  rw [abs_le] at hx
  have h1 : dx i + dx j = x := by unfold dx; omega
  have h2 : dy i + dy j = y := by unfold dy; omega
  rwa [h1,h2] at h

def point5 (x y : ℤ) : D5 := ⟨x,y⟩
def point35 (x y : ℤ) : D35 := ⟨x,y⟩

def witness5 : List ℕ :=
  [69647,1507329,225807,97793,69745,1507455,225905,97919,200207,131841,163073,68368,132353,95504,162561,68464,132479,95600,162687,200305,131967,163199,66049,94223,65794,96769,69649,225809,69743,225903,65918,96895] ++
  [66175,94321,132881,199424,162065,226560,131331,68882,94994,199534,226670,131453,67958,133497,96118,161657,201743,463120,487184,94225,226578,69133,66055,94733,97799,69235,66169,94835,97913,94319,201329,487280] ++
  [95747,4394260,4420372,4394348,4420460,163709,68974,133503,96514,198914,70418,66565,65798,98054,65914,98170,70510,95086,199038,71024,96638,161537,134417,67330,135437,159501,225813,68374,95510,68458,95594,200299] ++
  [225899,135539,159603,161663,134015,202767,70928,463636,2822167,2822249,159089,92944,200209,133377,200195,225795,225044,135957,132887,162071,1508373,134403,1539093,160515,162585,132977,162161,1508459,134525,1539179,160637,201068] ++
  [161651,136569,65651,162159,225917,200303,93040,95233,227074,97546,460042,487961,460150,488039,97654,202092,96634,1538169,68221,92528,68735,95359,69635,158997,69910,68890,95002,68966,69994,94058,2846825,136043] ++
  [67334,70169,65804,65549,67448,95867,223247,135425,159489,198918,227078,133895,161031,133383,158999,135959,462361,68107,95755,200550,225638,198763,462439,134009,201076,225140,135551,223345,69757,92014,73072,136461] ++
  [66314,160517,161543,3084060,3109148,69659,162075,160025,3084132,3109220,69733,94309,70247,93799,134523,160635,72721,93697,96010,228108,227445,72815,93823,70271,72976,90896,486676,134937,96793,132879,162063,68896] ++
  [199520,226656,131439,160097,67175,6780527,486764,91247,94982,463391,228626,96883,222572,158465,7018754,202755,223235,1512473,1535001,197394,7015967,159519,488714,66916,160613,228728,159585,133491,161145,1535079,156531,136575] ++
  [158591,90992,70657,1516304,225885,197486,71293,90478,74000,89872,204305,135941,158981,221972,72725,487457,131349,225827,199516,132975,487519,225132,136059,159099,1531152,201986,224002,97558,228969,97642,200564,463993] ++
  [202110,1531248,71807,92287,4399631,154383,90386,204052,95014,68954,95066,72809,91241,154481,71173,68111,95759,96532,6752879,483586,157959,202526,134433,225548,69157,66583,6780433,132377,132455,162663,227429,134495] ++
  [1535862,224098,203628,157055,138111,4397569,463654,482158,156929,224271,74006,89878,68870,465692,484636,160527,71201,93476,225062,1511208,131355,131429,163685,1536884,221289,74090,89962,141177,90745,221954,93992,204413] ++
  [219502,204158,222078,90751,89603,3089174,5447450,67868,96028,162141,65822,1539615,65890,73343,207375,155907,206610,219410,139013,1516037,158477,69163,198701,227373,198739,227411,69205,159573,226652,463963,202076,71261] ++
  [465505,158579,137075,158067,206702,221044,218737,75008,470288,139011,220183,74777,89113,90655,221984,135971,1536296,6754859,69422,226351,1539374,6754901,91996,204128,5466980,136049,139131,156027,139133,218735,221952,228146] ++
  [228192,201040,208750,75391,207226,219002,143633,152853,72739,161067,488479,163619,2847566,68177,95825,69458,4392031,4422751,72283,203612,93536,208238,77425,1513515,197920,1531515,88703,141057,153857,208913,154887,138509] ++
  [156429,205598,220446,224301,132389,162597,201811,224339,158037,154977,205154,221026,138611,140153,155001,470639,141695,153983,469348,218115,2829590,207383,218647,206618,74783,75038,1533995,463664,486704,132899,228646,69428] ++
  [226357,225104,202582,134501,135015,159081,137585,219494,207465,218729,209519,3100016,87553,220424,3085931,465776,217454,87679,215567,152835,77335,142617,221219,462136,135497,160073,4419404,137553,2843735,2842207,152957,80144] ++
  [205576,205068,220940,67364,2827642,143105,217091,470041,218139,141599,135455,223536,161573,159543,199737,226361,132437,162645,205919,220255,153441,219490,470119,151911,143231,151935,152447,478229,488248,142083,141063,153369] ++
  [77849,141593,157989,221713,137003,136503,162089,159027,69434,131373,163629,159053,136521,161627,94546,133467,73301,156017,470372,143723,77927,86119,85354,142203,481546,91159,67370,487997,66898,488003,1539410,96598] ++
  [72295,212081,472085,200227,95042,140631,154461,478315,212497,223285,65872,81262,81776,211983,150273,211218,214802,85768,469009,481297,482839,154409,94757,199743,226367,200510,162603,200516,225604,1512264,2823241,158025] ++
  [157515,4415573,219749,482150,144767,214129,82192,228688,74867,213521,151299,216328,144159,152865,207907,75560,90667,203317,131379,226369,95038,93763,68167,95815,220247,215910,151421,143741,214784,201279,197966,69719] ++
  [78457,214394,146711,2836762,78367,489025,134979,96578,201281,463682,157535,74323,210278,66121,198219,224066,211989,148761,153387,136997,158501,135467,202046,131895,163127,95558,68410,95546,131913,163145,224833,136539] ++
  [158043,216671,146793,214123,147315,2834453,1525532,145155,149763,80921,144165,142635,137505,137015,71741,69446,221259,205134,137567,77144,217946,1522020,474227,149885,210437,471308,478988,96823,1524327,215055,137535,215153] ++
  [463433,223319,476795,151313,210465,208146,142101,70723,463174,132413,162621,162627,1510967,92753,154473,76138,210527,144243,149369,81409,477962,147713,214304,216617,206369,89143,483901,91199,132921,94540,131393,74311] ++
  [75853,147297,146795,147839,84848,91946,224048,210545,212862,3098115,83491,91972,133431,162105,210188,213370,82814,132419,222791,142155,215906,148341,79216,478994,217105,214810,472874,77363,204074,141117,224845,160061] ++
  [468292,208977,84565,215127,216687,218912,209459,81523,81421,77365,218681,138069,475994,217874,84764,479002,2818360,480016,78853,212001,216627,205887,5466420,140609,224337,469318,207184,470384,477442,1521002,151833,211744] ++
  [215081,470330,73289,199745,486985,225598,1511256,1536344,161085,70970,221241,209742,81764,210202,215603,143165,217894,207164,84346,218645,215838,148257,147243,80686,83246,75823,135491,143171,151875,143195,147797,78200] ++
  [142719,482066,79736,209021,148779,77885,136013,218940,218958,85318,148337,146801,87914,145677,213587,140567,216609,206664,91201,132395,202793,150339,143651,204118,198683,224801,159033,480070,214856,3104106,489304,78935] ++
  [2826044,65882,147743,217416,76108,154439,84059,2830120,213304,144201,132905,218930,147267,208218,206459,88145,78620,214073,153429,205658,154917,467752,147522,472904,478285,142191,484363,211772,150839,216370,145731,213569] ++
  [144183,151353,139623,66677,206363,77626,86077,210985,209726,468812,80716,1519713,219464,208953,146753,158495,81184,146783,149861,145253]

lemma valid5 : tags measure5 point5 witness5 = true := by decide +kernel

lemma cover5 : covered 112 witness5 = true := by decide +kernel

def witness35 : List ℕ :=
  [68875,197381,225549,6389507,200563,6357373,95093,228731,4787723,227085,3110915,200465,852224,94991,490754,68977,459646,94580,10977147,199027,3082365,4813429,200976,94217,228871,463118,1114115,5471249,488192,5443346,226574,228100] ++
  [199538,198012,95602,228220,4786036,68219,882811,69751,197241,488311,228217,462859,228615,69388,225029,98060,68879,459779,227333,199439,197892,225552,200560,226673,198779,226421,201083,65908,3082613,487541,490243,197123] ++
  [197895,227088,881426,855406,97655,199024,226676,227961,460157,854021,224269,67334,97285,461585,95509,68468,853367,487282,96634,201843,224783,200973,225035,69137,65911,197497,197491,202099,68101,879374,1142289,97801] ++
  [3083538,4813076,3109742,1118831,857458,1144698,95867,227849,67337,5439497,852341,882028,491125,94831,198263,70769,198917,94979,70927,199428,5470470,228621,6360341,94229,3083540,3109740,69739,488815,5441402,226684,6780535,486260] ++
  [227195,4814083,4790287,67336,200978,201239,93973,880919,855913,1146225,6386795,883829,880241,461179,462341,224771,855302,95749,1114895,227341,197392,1146638,199034,93556,225139,881530,201341,488059,1142801,71189,66830,66065] ++
  [198259,199530,69757,6756875,95500,95237,1144841,96008,459793,227097,94490,69478,199015,4787069,6776437,221965,67439,6386539,204147,72715,1121036,222468,3086607,1118466,223508,202517,92693,853003,855835,228716,883819,94568] ++
  [71275,3110007,202604,94583,463727,222578,1142903,70523,91253,466702,200199,200219,197141,4813670,855404,72817,1118981,463622,91409,94984,226313,96532,10975502,200991,96623,201831,10946418,67436,93295,486778,90229,90892] ++
  [200450,72725,68366,226658,228971,464756,91909,71444,1116689,96017,853525,3108381,1114731,97385,3084899,67951,859502,204143,483698,90484,70781,220429,880504,204813,220937,93446,201735,228116,487457,462943,226403,197996] ++
  [1145195,224377,204911,3106673,70522,204407,202622,221048,4787482,197913,225827,1118307,463223,72197,223235,5463311,73999,5467400,485140,1119515,6781975,228632,225630,489823,197480,227943,5448561,1141115,201986,876559,198934,95267] ++
  [65893,68701,882793,860273,465925,481801,205583,90647,223517,96529,200482,94753,69466,95849,91241,467822,92024,222839,464140,853013,3083100,881245,73835,207219,204293,221721,198173,197918,68902,228651,95066,198761] ++
  [199018,205162,202616,6365821,221819,219392,219665,883229,853603,228194,879965,89711,220163,87310,71941,221191,202509,205593,1142027,224036,853277,227867,880423,227102,228895,69463,96613,461417,1118319,220526,92023,874354] ++
  [221817,76658,204295,75032,91675,6358304,69719,225130,221801,70691,97568,67679,97373,6778973,6360677,72544,202081,4788076,72311,71534,1121658,466555,218739,86645,89111,225581,76399,76913,77170,482683,77323,219408] ++
  [203534,199709,92711,460577,70445,96548,488276,228705,71257,199526,73594,77579,89347,876296,68119,1119530,96289,206704,74621,483607,90395,878113,93466,92713,93475,228145,852263,67421,877408,221795,466793,219500] ++
  [89464,220281,205949,205831,74504,218896,68384,96349,6781276,90635,75547,203561,71462,199458,96032,197417,94289,856657,1145178,226654,92761,463202,878687,876899,88681,1138551,78706,479092,86798,3092501,488752,6386227] ++
  [884521,4787536,92779,208656,76309,69400,484391,1116963,98090,5469006,228181,67420,1144157,93032,222047,90991,76648,863851,861562,202544,70450,94517,872309,84233,207367,216338,3089676,89611,877585,90397,69920,490537] ++
  [197976,95833,1119315,92518,465260,859247,69689,198229,227411,77317,3094284,87814,1136904,92954,202777,90922,6752036,6780710,201265,1144106,855880,883793,96599,72532,1142112,467290,222823,1124963,87910,76148,85868,468599] ++
  [76154,862843,218233,214285,85262,87301,211827,79631,866062,207116,482060,204311,861982,222743,70426,465197,68135,66863,197163,97105,197461,198997,6362449,202061,89948,203369,219745,5449847,219507,87820,1119008,460591] ++
  [881452,1115976,79229,864773,217351,83473,217097,215573,480023,221741,227120,66611,97357,199499,202058,863587,86392,865403,214131,202018,95789,5444405,3082032,227919,4814152,1126664,1135368,4795150,466961,880163,4785989,70213] ++
  [489809,94295,75610,87904,4806002,871535,1125752,873335,85370,86045,228662,213263,85007,208141,209433,76583,1123622,876848,224297,488234,75094,207194,207989,78202,83057,211065,209788,78871,224315,1118783,225109,211981] ++
  [213260,217378,74035,4791097,227377,460339,96065,198735,222049,208734,217203,209015,82802,81679,211993,205841,199729,215675,83714,212759,82196,80660,87055,215837,78110,1137447,75055,3081011,97604,66890,880723,73805] ++
  [219733,77660,81772,81521,80254,868114,84254,78112,4809785,228923,10975545,197189,68417,880465,4791367,219495,87145,214378,872305,83323,1130243,471049,82696,207917,226371,67141,214279,79619,1129233,87319,204063,466723] ++
  [90406,91948,1139771,226612,1116473,69451,94267,73562,73568,477559,80242,1125393,5470529,206415,82949,92996,487240,95051,70972,95303,90695,76369,76136,81019,3096954,85003,211214,76061,85802,205620,225074,198973] ++
  [228668,70465,205640,220492,78166,78937,207977,211809,210290,80503,210192,82184,1133585,218911,224054,227132,97351,67394,463181,201012,73543,71249,76627,75875,84335,857906,70472,222530,218959,219743,217869,205855] ++
  [90665,93755,6357314,222781,207185,86882,216679,211818,81013,82295,77339,872240,91958,69679,200255,67384,201797,221759,224072,220486,84328,215932,215153,475942,866093,216368,223307,202805,218954,207198,211286,210539] ++
  [212852,81187,68149,83989,84766,83756,861484,76603,876338,95554,96331,220227,3102279,87641,865897,871270,210553,211231,200237,202817,215813,1127453,88103,75077,92485,85073,216417,210535,473954,863039,69415,201771] ++
  [208196,210252,213360,466744,1114445,10292018,4807231,1123152,216396,79435,1133916,868951,208746,472946,479512,218924,864575,1142585,93500,217925,865351,209501,2834539,209525,217465,876103,470615,228648,93493,214097,85256,876085] ++
  [872279,77687,1135926,90452,89141,75829,82256,215129,214109,222731,203325,83555,80678,80929,215083,79931,1121087,878926,90431,217420,1126698,214065,79678,215619,204863,217931,81485,201995,1133357,82774,213599,77624] ++
  [214324,82772,3091037,211769,210210,877643,91982,89909,216422,88355,473681,1129049,216354,866602,1130543,207174,80726,222761,75064,467507,213563,472904,215876,213315,5463380,217133,219473,77389,1121375,81479,92506,98156] ++
  [81206,77381,83513,867640,84814,861023,209713,86099,91954,85069,85019,866140,473639,207216,88898]

lemma valid35 : tags measure35 point35 witness35 = true := by decide +kernel

lemma cover35 : covered 112 witness35 = true := by decide +kernel

theorem square5 (f : PowerSeries D5)
    (hx : |(constantCoeff f).re| ≤ 112) (hy : |(constantCoeff f).im| ≤ 112) : SeriesSum f := by
  apply of_base5 f
  exact grid_cover measure5 point5 (fun _ _ _ _ => rfl) valid5 cover5 (by decide)
    (constantCoeff f).re (constantCoeff f).im (by simpa using hx) (by simpa using hy)

theorem square35 (f : PowerSeries D35)
    (hx : |(constantCoeff f).re| ≤ 112) (hy : |(constantCoeff f).im| ≤ 112) : SeriesSum f := by
  apply of_base35 f
  exact grid_cover measure35 point35 (fun _ _ _ _ => rfl) valid35 cover35 (by decide)
    (constantCoeff f).re (constantCoeff f).im (by simpa using hx) (by simpa using hy)

end Grid

def UniqueOver (x : R) := ∀ I J : Ideal R, I.IsMaximal → J.IsMaximal → x ∈ I → x ∈ J → I ≤ J

lemma neg_block {x : R} (h : AtomicBlock x) : AtomicBlock (-x) := by
  refine ⟨mt (IsUnit.neg_iff x).mp h.1,?_⟩
  intro a b he hc
  have hh := h.2 a (-b) (by rw [mul_neg,← he,neg_neg]) hc.neg_right
  rwa [IsUnit.neg_iff] at hh

lemma multiply_block [IsDomain R] {x d : R} (h : AtomicBlock x) (hd : d ≠ 0)
    (hu : UniqueOver d) {I : Ideal R} (hi : I.IsMaximal) (hx : x ∈ I) (hm : d ∈ I) :
    AtomicBlock (d*x) := by
  have aux (a b : R) (he : d*x = a*b) (hc : IsCoprime a b) (hb : b ∉ I) : IsUnit b := by
    have hdb : IsCoprime d b := coprime_all fun J hj hjd hy => hb (hu _ _ hj hi hjd hm hy)
    obtain ⟨s,rfl⟩ := hdb.dvd_of_dvd_mul_right (show d ∣ a*b from ⟨x,he.symm⟩)
    have he' : x = s*b := mul_left_cancel₀ hd (he.trans (mul_assoc ..))
    have hs : s ∈ I := (hi.isPrime.mem_or_mem (he' ▸ hx : s*b ∈ I)).resolve_right hb
    exact (h.2 s b he' hc.of_mul_left_right).resolve_left fun hh =>
      hi.ne_top (I.eq_top_of_isUnit_mem hs hh)
  refine ⟨fun h' => h.1 (IsUnit.mul_iff.mp h').2,?_⟩
  intro a b he hc
  by_cases hb : b ∈ I
  · left
    apply aux b a (he.trans (mul_comm ..)) hc.symm
    intro ha
    obtain ⟨u,v,he'⟩ := hc
    apply (Ideal.isMaximal_iff.mp hi).1
    rw [← he']
    exact I.add_mem (I.mul_mem_left _ ha) (I.mul_mem_left _ hb)
  exact .inr (aux a b he hc hb)

lemma double_base [IsDomain R] (h2 : (2:R) ≠ 0) (hu : UniqueOver (2:R)) {x : R}
    (hx : x ≠ 0) (ha : AtomicBlock x) {I : Ideal R} (hi : I.IsMaximal)
    (he : x ∈ I) (ht : (2:R) ∈ I) : BaseSum x := by
  exact ⟨-x,2*x,neg_ne_zero.mpr hx,mul_ne_zero h2 hx,neg_block ha,
    multiply_block ha h2 hu hi he ht,by ring⟩

lemma two5 : UniqueOver (2:D5) := by
  intro I J hi hj h₁ h₂ x hx
  exact (Ramified.at_two hj h₂ x).mpr ((Ramified.at_two hi h₁ x).mp hx)

lemma two35 : UniqueOver (2:D35) := by
  intro I J hi _ h₁ h₂ x hx
  let n := QuadraticAlgebra.norm x
  have hh : (n:D35) ∈ I := by
    have he : (n:D35) = x * star x := by
      have hmap : algebraMap ℤ D35 n = (n:D35) := by
        simpa only [Int.cast_id] using map_intCast (algebraMap ℤ D35) n
      rw [← hmap]
      exact QuadraticAlgebra.algebraMap_norm_eq_mul_star x
    rw [he]
    exact I.mul_mem_right _ hx
  have h : 2 ∣ n := by
    by_contra hn
    have he : n = 2*(n/2)+1 := by omega
    apply (Ideal.isMaximal_iff.mp hi).1
    have hc := congrArg (fun z : ℤ => (z:D35)) he
    simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one] at hc
    rw [hc] at hh
    simpa using I.sub_mem hh (I.mul_mem_right ((n/2:ℤ):D35) h₁)
  have he : x.re % 2 = 0 ∧ x.im % 2 = 0 := by
    have hm : (x.re % 2)*(x.re % 2) % 2 +
        (x.re % 2)*(x.im % 2) % 2 + (x.im % 2)*(x.im % 2) % 2 =
        (x.re*x.re) % 2 + (x.re*x.im) % 2 + (x.im*x.im) % 2 := by
      simp only [← Int.mul_emod]
    have hn : n = x.re*x.re+x.re*x.im+9*(x.im*x.im) := by
      unfold n
      rw [QuadraticAlgebra.norm_def]
      ring
    rcases (by omega : x.re % 2 = 0 ∨ x.re % 2 = 1) with h1|h1 <;>
      rcases (by omega : x.im % 2 = 0 ∨ x.im % 2 = 1) with h2|h2 <;>
      rw [h1,h2] at hm <;> norm_num at hm <;> omega
  apply J.mem_of_dvd _ h₂
  refine ⟨⟨x.re/2,x.im/2⟩,?_⟩
  apply QuadraticAlgebra.ext
  · change x.re = 2*(x.re/2)+ -9*0*(x.im/2)
    omega
  · change x.im = 2*(x.im/2)+0*(x.re/2)+1*0*(x.im/2)
    omega

lemma plus_linear [IsDomain R] (f : PowerSeries R) (h : AtomicBlock (constantCoeff f))
    (u : R) (hu : IsUnit u) (hv : IsCoprime (constantCoeff f) (coeff 1 f-u)) : SeriesSum f := by
  let g : PowerSeries R := C u*X
  have h₀ : constantCoeff g = 0 := by simp [g]
  have h₁ : coeff 1 g = u := by simp [g]
  refine ⟨g,f-g,(zero_const_iff h₀).mpr (by rwa [h₁]),?_,by abel⟩
  exact block_sufficient (by rwa [map_sub,h₀,sub_zero])
    (by rwa [map_sub,h₀,sub_zero,map_sub,h₁])

lemma missing {x y : R} (h : ¬ IsCoprime x y) :
    ∃ I : Ideal R, I.IsMaximal ∧ x ∈ I ∧ y ∈ I := by
  by_contra! he
  exact h (coprime_all he)

def Clash (x c : R) :=
  (∀ I : Ideal R, I.IsMaximal → x ∈ I → (2:R) ∉ I) ∧
  ∃ I J : Ideal R, I.IsMaximal ∧ J.IsMaximal ∧ I ≠ J ∧
    x ∈ I ∧ x ∈ J ∧ c-1 ∈ I ∧ c-(-1) ∈ J

theorem exceptional [IsDomain R] (h : NonzeroLift R) (h2 : (2:R) ≠ 0) (hu : UniqueOver (2:R))
    (f : PowerSeries R) (hn : constantCoeff f ≠ 0) (ha : AtomicBlock (constantCoeff f))
    (hf : ¬ SeriesSum f) : Clash (constantCoeff f) (coeff 1 f) := by
  have no : ∀ I : Ideal R, I.IsMaximal → constantCoeff f ∈ I → (2:R) ∉ I := by
    intro I hi hx he
    exact hf (h _ (double_base h2 hu hn ha hi hx he))
  obtain ⟨I,hi,hi₁,hi₂⟩ := missing (mt (plus_linear f ha 1 isUnit_one) hf)
  obtain ⟨J,hj,hj₁,hj₂⟩ := missing (mt (plus_linear f ha (-1) isUnit_neg_one) hf)
  refine ⟨no,I,J,hi,hj,?_,hi₁,hj₁,hi₂,hj₂⟩
  rintro rfl
  apply no I hi hi₁
  convert I.sub_mem hj₂ hi₂ using 1
  ring

lemma single_support [IsDomain R] (h : NonzeroLift R) (h2 : (2:R) ≠ 0) (hu : UniqueOver (2:R))
    (f : PowerSeries R) (hn : constantCoeff f ≠ 0) (ha : ¬ IsUnit (constantCoeff f))
    (hs : UniqueOver (constantCoeff f)) : SeriesSum f := by
  by_contra hf
  have hh : AtomicBlock (constantCoeff f) := by
    simpa using (power_block hn ha hs (k:=1) (by decide)).2
  obtain ⟨_,I,J,hi,hj,hne,hx,hy,_⟩ := exceptional h h2 hu f hn hh hf
  exact hne (hi.eq_of_le hj.ne_top (hs I J hi hj hx hy))

theorem single5 (f : PowerSeries D5) (hn : constantCoeff f ≠ 0) (ha : ¬ IsUnit (constantCoeff f))
    (hs : UniqueOver (constantCoeff f)) : SeriesSum f := by
  have := domain5
  exact single_support of_base5 (by decide) two5 f hn ha hs

theorem single35 (f : PowerSeries D35) (hn : constantCoeff f ≠ 0) (ha : ¬ IsUnit (constantCoeff f))
    (hs : UniqueOver (constantCoeff f)) : SeriesSum f := by
  have := domain35
  exact single_support of_base35 (by decide) two35 f hn ha hs

theorem of_irred {f : PowerSeries R} (hf : Irreducible (constantCoeff f)) : Irreducible f := by
  refine ⟨mt isUnit_iff_constantCoeff.mp hf.not_isUnit,?_⟩
  intro a b he
  rw [isUnit_iff_constantCoeff,isUnit_iff_constantCoeff]
  exact hf.isUnit_or_isUnit (by rw [he,map_mul])

lemma atom_sum [IsDomain R] (f : PowerSeries R) (hf : Irreducible (constantCoeff f)) :
    SeriesSum f := by
  refine ⟨X,f-X,prime_X.irreducible,of_irred ?_,by abel⟩
  rwa [map_sub,constantCoeff_X,sub_zero]

def Remaining (x c : R) : Prop :=
  x ≠ 0 ∧ ¬ Irreducible x ∧ ¬ BaseSum x ∧ (¬ AtomicBlock x ∨ Clash x c)

theorem obstruction [IsDomain R] (h : NonzeroLift R) (h2 : (2:R) ≠ 0) (hu : UniqueOver (2:R))
    (f : PowerSeries R) (hn : constantCoeff f ≠ 0) (hf : ¬ SeriesSum f) :
    Remaining (constantCoeff f) (coeff 1 f) := by
  refine ⟨hn,mt (atom_sum f) hf,mt (h f) hf,?_⟩
  exact or_iff_not_imp_left.mpr fun ha => exceptional h h2 hu f hn (not_not.mp ha) hf

theorem remaining5 :
    (∀ f : PowerSeries D5, SeriesSum f) ↔
      ∀ a c : D5, (112 < |a.re| ∨ 112 < |a.im|) → Remaining a c → SeriesSum (line a c) := by
  refine ⟨fun h _ _ _ _ => h _,?_⟩
  intro h f
  have := domain5
  by_contra hf
  have hp : 112 < |(constantCoeff f).re| ∨ 112 < |(constantCoeff f).im| := by
    by_contra! hl
    exact hf (Grid.square5 f hl.1 hl.2)
  have hn : constantCoeff f ≠ 0 := by
    intro he
    simp [he] at hp
  exact hf ((cutoff of_base5 f).mpr
    (h _ _ hp (obstruction of_base5 (by decide) two5 f hn hf)))

theorem remaining35 :
    (∀ f : PowerSeries D35, SeriesSum f) ↔
      ∀ a c : D35, (112 < |a.re| ∨ 112 < |a.im|) → Remaining a c → SeriesSum (line a c) := by
  refine ⟨fun h _ _ _ _ => h _,?_⟩
  intro h f
  have := domain35
  by_contra hf
  have hp : 112 < |(constantCoeff f).re| ∨ 112 < |(constantCoeff f).im| := by
    by_contra! hl
    exact hf (Grid.square35 f hl.1 hl.2)
  have hn : constantCoeff f ≠ 0 := by
    intro he
    simp [he] at hp
  exact hf ((cutoff of_base35 f).mpr
    (h _ _ hp (obstruction of_base35 (by decide) two35 f hn hf)))

def WeakSum (x : R) := ∃ a b : R, AtomicBlock a ∧ AtomicBlock b ∧ a+b=x

theorem even_iff [IsDomain R] (h : NonzeroLift R) (h2 : (2:R) ≠ 0) (hu : UniqueOver (2:R))
    (f : PowerSeries R) (hn : constantCoeff f ≠ 0) {I : Ideal R} (hi : I.IsMaximal)
    (ht : (2:R) ∈ I) (hx : constantCoeff f ∈ I) :
    SeriesSum f ↔ WeakSum (constantCoeff f) := by
  constructor
  · rintro ⟨g,k,hg,hk,rfl⟩
    exact ⟨_,_,block_needed hg,block_needed hk,(map_add ..).symm⟩
  rintro ⟨a,b,ha,hb,he⟩
  apply h f
  by_cases h₁ : a = 0
  · rw [h₁,zero_add] at he
    exact double_base h2 hu hn (he ▸ hb) hi hx ht
  by_cases h₂ : b = 0
  · rw [h₂,add_zero] at he
    exact double_base h2 hu hn (he ▸ ha) hi hx ht
  exact ⟨a,b,h₁,h₂,ha,hb,he⟩

def PairByNorm (M : Measure R) (z : R) :=
  ∃ a : R, Pass (M.N a) ∧ Pass (M.N (z-a))

lemma by_norm (M : Measure R) {z : R} (h : PairByNorm M z) : BaseSum z := by
  obtain ⟨a,ha,hb⟩ := h
  simpa only [add_sub_cancel] using M.pair (x:=a) (y:=z-a) ha hb

theorem close5
    (h : ∀ a : D5, 112 < |a.re| ∨ 112 < |a.im| → BaseSum a) :
    ∀ f : PowerSeries D5, SeriesSum f := by
  apply remaining5.mpr
  intro a c hp hr
  exact (hr.2.2.1 (h a hp)).elim

theorem close35
    (h : ∀ a : D35, 112 < |a.re| ∨ 112 < |a.im| → BaseSum a) :
    ∀ f : PowerSeries D35, SeriesSum f := by
  apply remaining35.mpr
  intro a c hp hr
  exact (hr.2.2.1 (h a hp)).elim

theorem norm5
    (h : ∀ a : D5, 112 < |a.re| ∨ 112 < |a.im| → PairByNorm measure5 a) :
    ∀ f : PowerSeries D5, SeriesSum f :=
  close5 fun a ha => by_norm measure5 (h a ha)

theorem norm35
    (h : ∀ a : D35, 112 < |a.re| ∨ 112 < |a.im| → PairByNorm measure35 a) :
    ∀ f : PowerSeries D35, SeriesSum f :=
  close35 fun a ha => by_norm measure35 (h a ha)

namespace Double

variable {I : Ideal R} {a b : R}

structure Node (I : Ideal R) (a b : R) : Prop where
  max : I.IsMaximal
  small : a ∈ I^2
  member : b ∈ I
  gen : ∀ x ∈ I, ∃ u v : R, u*b + v*a = x
  direction : ∃ w ∈ I, ∃ t ∉ I, w*b + t*a = 0

def bump (g : PowerSeries R) (n : ℕ) (x : R) := g + C x * X^n

lemma bump_low {k n : ℕ} (g : PowerSeries R) (x : R) (h : k < n) :
    coeff k (bump g n x) = coeff k g := by
  simp [bump,coeff_X_pow,h.ne]

lemma bump_zero {n : ℕ} (g : PowerSeries R) (x : R) (h : 0 < n) :
    constantCoeff (bump g n x) = constantCoeff g := by
  rw [← coeff_zero_eq_constantCoeff]
  exact bump_low g x h

lemma bump_pair (g h : PowerSeries R) (x y : R) (n k : ℕ) :
    coeff k (bump g n x * bump h n y) =
      coeff k (g*h) +
        (if n ≤ k then x*coeff (k-n) h + y*coeff (k-n) g else 0) +
        (if k=n+n then x*y else 0) := by
  have he : bump g n x * bump h n y =
      g*h + (C x*h+C y*g)*X^n + C (x*y)*X^(n+n) := by
    rw [map_mul,pow_add]
    unfold bump
    ring
  rw [he,map_add,map_add,coeff_mul_X_pow',map_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,
    coeff_X_pow,mul_ite,mul_one,mul_zero]

lemma bump_through (g h : PowerSeries R) (x y : R) {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : k ≤ n) :
    coeff k (bump g n x * bump h n y) =
      coeff k (g*h) + if k=n then x*constantCoeff h + y*constantCoeff g else 0 := by
  rw [bump_pair,ite_eq_right (by omega : k ≠ n+n),add_zero]
  split_ifs with he he' he'
  · rw [he',Nat.sub_self,coeff_zero_eq_constantCoeff]
  · omega
  · omega
  · rfl

structure Match (f : PowerSeries R) (I : Ideal R) (a b : R) (n : ℕ)
    (g h : PowerSeries R) : Prop where
  left : constantCoeff g = a
  right : constantCoeff h = b
  agree : ∀ k ≤ n, coeff k (g*h) = coeff k f
  next : coeff (n+1) f - coeff (n+1) (g*h) ∈ I

lemma solve_mod (hi : I.IsMaximal) {x : R} (hx : x ∉ I) (c : R) :
    ∃ s : R, c - s*x ∈ I := by
  obtain ⟨y,i,hi',hy⟩ := hi.exists_inv hx
  refine ⟨c*y,?_⟩
  convert I.mul_mem_left c hi' using 1
  linear_combination -c*hy

/-- A factorization with unequal orders at I, and coefficient ideal I^d. -/
structure PowerNode (I : Ideal R) (d : ℕ) (a b : R) : Prop where
  max : I.IsMaximal
  pos : 0 < d
  small : a ∈ I^(d+1)
  member : b ∈ I^d
  gen : ∀ x ∈ I^d, ∃ u v : R, u*b + v*a = x
  direction : ∃ w ∈ I, ∃ t ∉ I, w*b + t*a = 0

variable {d : ℕ}

/-- Lift the correction to any ideal power. The quadratic term may be
nonzero at the first step of a series factorization. -/
lemma correct_power (hi : I.IsMaximal) {x y : R} (hx : x ∉ I) (hy : y ∈ I)
    (c : R) (n : ℕ) : ∃ s : R, c - s*x - s^2*y ∈ I^n := by
  obtain ⟨v,hv⟩ := solve_mod hi hx 1
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := ih
    let e := c-s*x-s^2*y
    have hδ : e*v ∈ I^n := (I^n).mul_mem_right _ hs
    refine ⟨s+e*v,?_⟩
    rw [pow_succ]
    have h₁ : e*(1-v*x) ∈ I^n*I := Ideal.mul_mem_mul hs hv
    have h₂ : e*v*((2*s+e*v)*y) ∈ I^n*I := Ideal.mul_mem_mul hδ (I.mul_mem_left _ hy)
    convert (I^n*I).sub_mem h₁ h₂ using 1
    dsimp [e]
    ring

lemma PowerNode.exact_step {n : ℕ} {f g h : PowerSeries R} (N : PowerNode I d a b)
    (ha : Match f (I^d) a b n g h) :
    ∃ x y : R, ∀ k ≤ n+1, coeff k (bump g (n+1) x * bump h (n+1) y) = coeff k f := by
  obtain ⟨u,v,he⟩ := N.gen _ ha.next
  refine ⟨u,v,?_⟩
  intro k hk
  rw [bump_through g h u v (by omega) k hk,ha.left,ha.right]
  by_cases hkn : k = n+1
  · rw [ite_eq_left hkn,hkn,he,add_sub_cancel]
  rw [ite_eq_right hkn,add_zero]
  exact ha.agree k (by omega)

lemma PowerNode.first {f g h : PowerSeries R} (N : PowerNode I d a b)
    (hg : constantCoeff g = a) (hh : constantCoeff h = b)
    (he : coeff 1 (g*h) = coeff 1 f) (hf : coeff 1 f ∉ I^(d+1)) :
    coeff 1 g ∉ I := by
  intro hm
  apply hf
  rw [← he,coeff_one_mul,hg,hh]
  exact (I^(d+1)).add_mem (by rw [pow_succ'];exact Ideal.mul_mem_mul hm N.member)
    ((I^(d+1)).mul_mem_left _ N.small)

lemma PowerNode.patch {n : ℕ} {f g h : PowerSeries R} (N : PowerNode I d a b) (hn : 0 < n)
    (hg : constantCoeff g = a) (hh : constantCoeff h = b)
    (he : ∀ k ≤ n, coeff k (g*h) = coeff k f) (hf : coeff 1 f ∉ I^(d+1)) :
    ∃ x y : R, Match f (I^d) a b n (bump g n x) (bump h n y) := by
  have h₁ := N.first hg hh (he 1 hn) hf
  obtain ⟨w,hw,t,ht,hd⟩ := N.direction
  have hnz : w*coeff 1 h + t*coeff 1 g ∉ I := by
    intro h'
    apply N.max.isPrime.mul_notMem ht h₁
    simpa using I.sub_mem h' (I.mul_mem_right (coeff 1 h) hw)
  let y := if n+1=n+n then w*t else 0
  have hy : y ∈ I := by
    unfold y
    split
    · exact I.mul_mem_right _ hw
    exact I.zero_mem
  obtain ⟨s,hs⟩ := correct_power N.max hnz hy (coeff (n+1) f - coeff (n+1) (g*h)) d
  refine ⟨s*w,s*t,(bump_zero _ _ hn).trans hg,(bump_zero _ _ hn).trans hh,?_,?_⟩
  · intro k hk
    rw [bump_through g h _ _ hn _ hk,he k hk,hg,hh]
    have he' : s*w*b + s*t*a = 0 := by linear_combination s*hd
    simp [he']
  · rw [bump_pair,ite_eq_left (by omega : n ≤ n+1),show n+1-n=1 by omega]
    convert hs using 1
    unfold y
    split <;> ring

variable {f : PowerSeries R}

lemma PowerNode.step (N : PowerNode I d a b) (hf : coeff 1 f ∉ I^(d+1)) {n : ℕ} {g h : PowerSeries R}
    (ha : Match f (I^d) a b n g h) :
    ∃ g' h' : PowerSeries R, Match f (I^d) a b (n+1) g' h' ∧
      ∀ k ≤ n, coeff k g' = coeff k g ∧ coeff k h' = coeff k h := by
  obtain ⟨x,y,he⟩ := N.exact_step ha
  obtain ⟨u,v,hm⟩ := N.patch (by omega : 0 < n+1)
    ((bump_zero _ _ (by omega)).trans ha.left) ((bump_zero _ _ (by omega)).trans ha.right) he hf
  refine ⟨_,_,hm,?_⟩
  intro k hk
  simp only [bump_low _ _ (by omega : k < n+1),and_self]

lemma PowerNode.initial (_N : PowerNode I d a b) (h₀ : constantCoeff f = a*b) (h₁ : coeff 1 f ∈ I^d) :
    Match f (I^d) a b 0 (C a) (C b) := by
  refine ⟨by simp,by simp,?_,?_⟩
  · intro k hk
    rw [Nat.eq_zero_of_le_zero hk,coeff_zero_eq_constantCoeff,map_mul,h₀]
    simp
  simpa only [← map_mul,zero_add,coeff_C,one_ne_zero,ite_false,sub_zero] using h₁

theorem PowerNode.factor (N : PowerNode I d a b)
    (h₀ : constantCoeff f = a*b) (h₁ : coeff 1 f ∈ I^d) (hf : coeff 1 f ∉ I^(d+1)) :
    ∃ g h : PowerSeries R, f = g*h ∧ constantCoeff g = a ∧ constantCoeff h = b := by
  let V (n : ℕ) := {p : PowerSeries R × PowerSeries R // Match f (I^d) a b n p.1 p.2}
  have step (n : ℕ) (p : V n) : ∃ q : V (n+1), ∀ k ≤ n,
      coeff k q.val.1 = coeff k p.val.1 ∧ coeff k q.val.2 = coeff k p.val.2 := by
    obtain ⟨g,h,hm,he⟩ := N.step hf p.property
    exact ⟨⟨(g,h),hm⟩,he⟩
  let seq : ∀ n, V n := Nat.rec (motive:=V)
    ⟨(C a,C b),N.initial h₀ h₁⟩ (fun n p => (step n p).choose)
  let g := PowerSeries.mk (fun i => coeff i (seq i).val.1)
  let h := PowerSeries.mk (fun i => coeff i (seq i).val.2)
  have stable (k n : ℕ) (hk : k ≤ n) :
      coeff k g = coeff k (seq n).val.1 ∧ coeff k h = coeff k (seq n).val.2 := by
    induction n,hk using Nat.le_induction with
    | base => simp [g,h]
    | succ n hk ih =>
      have he : coeff k (seq (n+1)).val.1 = coeff k (seq n).val.1 ∧
          coeff k (seq (n+1)).val.2 = coeff k (seq n).val.2 :=
        (step n (seq n)).choose_spec k hk
      exact ⟨ih.1.trans he.1.symm,ih.2.trans he.2.symm⟩
  refine ⟨g,h,?_,?_,?_⟩
  · ext n
    rw [← (seq n).property.agree n le_rfl,coeff_mul,coeff_mul]
    refine Finset.sum_congr rfl fun ⟨i,j⟩ hij => ?_
    have he : i+j=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    exact congrArg₂ (· * ·) (stable i n (by omega)).1.symm (stable j n (by omega)).2.symm
  · simpa only [coeff_zero_eq_constantCoeff] using
      (stable 0 0 le_rfl).1.trans (by rw [coeff_zero_eq_constantCoeff];exact (seq 0).property.left)
  · simpa only [coeff_zero_eq_constantCoeff] using
      (stable 0 0 le_rfl).2.trans (by rw [coeff_zero_eq_constantCoeff];exact (seq 0).property.right)

lemma Node.asPower (N : Node I a b) : PowerNode I 1 a b :=
  ⟨N.max,by decide,N.small,by simpa using N.member,by simpa using N.gen,N.direction⟩

lemma Node.exact_step {n : ℕ} {f g h : PowerSeries R} (N : Node I a b)
    (ha : Match f I a b n g h) :
    ∃ x y : R, ∀ k ≤ n+1, coeff k (bump g (n+1) x * bump h (n+1) y) = coeff k f := by
  exact N.asPower.exact_step (by simpa using ha : Match f (I^1) a b n g h)

lemma Node.first {f g h : PowerSeries R} (N : Node I a b)
    (hg : constantCoeff g = a) (hh : constantCoeff h = b)
    (he : coeff 1 (g*h) = coeff 1 f) (hf : coeff 1 f ∉ I^2) :
    coeff 1 g ∉ I := by
  exact N.asPower.first hg hh he hf

lemma Node.patch {n : ℕ} {f g h : PowerSeries R} (N : Node I a b) (hn : 0 < n)
    (hg : constantCoeff g = a) (hh : constantCoeff h = b)
    (he : ∀ k ≤ n, coeff k (g*h) = coeff k f) (hf : coeff 1 f ∉ I^2) :
    ∃ x y : R, Match f I a b n (bump g n x) (bump h n y) := by
  simpa using N.asPower.patch hn hg hh he hf

lemma Node.step (N : Node I a b) (hf : coeff 1 f ∉ I^2) {n : ℕ} {g h : PowerSeries R}
    (ha : Match f I a b n g h) :
    ∃ g' h' : PowerSeries R, Match f I a b (n+1) g' h' ∧
      ∀ k ≤ n, coeff k g' = coeff k g ∧ coeff k h' = coeff k h := by
  simpa using N.asPower.step hf (by simpa using ha : Match f (I^1) a b n g h)

lemma Node.initial (_N : Node I a b) (h₀ : constantCoeff f = a*b) (h₁ : coeff 1 f ∈ I) :
    Match f I a b 0 (C a) (C b) := by
  simpa using _N.asPower.initial h₀ (by simpa using h₁)

theorem Node.factor (N : Node I a b)
    (h₀ : constantCoeff f = a*b) (h₁ : coeff 1 f ∈ I) (hf : coeff 1 f ∉ I^2) :
    ∃ g h : PowerSeries R, f = g*h ∧ constantCoeff g = a ∧ constantCoeff h = b := by
  exact N.asPower.factor h₀ (by simpa using h₁) hf

theorem Node.obstruct (N : Node I a b)
    (h₀ : constantCoeff f = a*b) (h₁ : coeff 1 f ∈ I) (hf : coeff 1 f ∉ I^2) :
    ¬ Irreducible f := by
  intro hir
  obtain ⟨g,h,he,hg,hh⟩ := N.factor h₀ h₁ hf
  have h := hir.isUnit_or_isUnit he
  rw [isUnit_iff_constantCoeff,isUnit_iff_constantCoeff,hg,hh] at h
  rcases h with ha|hb
  · have he : I^2 ≤ I := by rw [sq];exact Ideal.mul_le_left
    exact N.max.ne_top (I.eq_top_of_isUnit_mem (he N.small) ha)
  exact N.max.ne_top (I.eq_top_of_isUnit_mem N.member hb)

lemma node_of_order [IsDedekindDomain R] (hi : I.IsMaximal) {n : ℕ} (hn : 2 ≤ n)
    (ha : Ideal.span {a} = I^n) (hb : b ∈ I) (hb' : b ∉ I^2) : Node I a b := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr hb)
  have hj : ¬ J ≤ I := by
    intro hle
    apply hb'
    apply (Ideal.span_singleton_le_iff_mem _).mp
    rw [hJ,sq]
    exact Ideal.mul_mono le_rfl hle
  have hc : IsCoprime I J := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra h
    exact hj ((hi.eq_of_le h le_sup_left).symm ▸ (le_sup_right : J ≤ I ⊔ J))
  have he : I = Ideal.span {b} ⊔ Ideal.span {a} := by
    have h : I^m ⊔ J = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hc.pow_left
    rw [hJ,ha,pow_succ',sup_comm,← Ideal.mul_sup,h,Ideal.mul_top]
  refine ⟨hi,?_,hb,?_,?_⟩
  · exact (Ideal.span_singleton_le_iff_mem _).mp (ha.le.trans (Ideal.pow_le_pow_right hn))
  · intro x hx
    rw [he] at hx
    obtain ⟨y,hy,z,hz,hyz⟩ := Submodule.mem_sup.mp hx
    obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp hy
    obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hz
    exact ⟨u,v,by rw [mul_comm u,mul_comm v,hyz]⟩
  · have hh : a ∈ I*I^m := by
      rw [← pow_succ',← ha]
      exact Ideal.mem_span_singleton_self _
    rw [he,Ideal.sup_mul] at hh
    obtain ⟨y,hy,z,hz,hz'⟩ := Submodule.mem_sup.mp hh
    obtain ⟨w,hw,rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
    obtain ⟨v,hv,rfl⟩ := Ideal.mem_span_singleton_mul.mp hz
    rw [← he] at hw hv
    have hm : I^m ≤ I := Ideal.pow_le_self (by omega)
    refine ⟨w,hm hw,v-1,?_,by linear_combination hz'⟩
    intro hh'
    apply (Ideal.isMaximal_iff.mp hi).1
    simpa using I.sub_mem (hm hv) hh'

lemma exhaust [IsDedekindDomain R] {d x : R} (hu : ¬ IsUnit d) (hx : x ≠ 0) :
    ∃ k : ℕ, ∃ b : R, x = d^k*b ∧ ¬ d ∣ b := by
  induction x using (wellFounded_dvdNotUnit (α:=R)).induction with
  | h x ih =>
    by_cases hd : d ∣ x
    · obtain ⟨y,he⟩ := hd
      have hn : y ≠ 0 := right_ne_zero_of_mul (he ▸ hx : d*y ≠ 0)
      obtain ⟨k,b,hb,hb'⟩ := ih y ⟨hn,d,hu,he.trans (mul_comm d y)⟩ hn
      exact ⟨k+1,b,by rw [he,hb,pow_succ',mul_assoc],hb'⟩
    exact ⟨0,x,by simp,hd⟩

lemma same_support {K : Ideal R} (hi : I.IsMaximal) (hk : K.IsMaximal)
    {n : ℕ} (ha : Ideal.span {a} = I^n) (h : a ∈ K) : I = K := by
  apply hi.eq_of_le hk.ne_top
  intro x hx
  apply hk.isPrime.mem_of_pow_mem n
  exact ((Ideal.span_singleton_le_iff_mem _).mpr h) (by rw [ha]; exact Ideal.pow_mem_pow hx _)

def Twice (I : Ideal R) (x : R) := I.IsMaximal ∧ x ∈ I^2

def Thin (x : R) := ∀ I J : Ideal R, Twice I x → Twice J x → I = J

def Squares (A : Type) [CommRing A] := ∀ I : Ideal A, I.IsMaximal → (I^2).IsPrincipal

lemma choose_node [IsDedekindDomain R] (hs : Squares R) {x : R} (hx : x ≠ 0)
    (ha : AtomicBlock x) {J : Ideal R} (hij : I ≠ J) (hi : Twice I x) (hj : Twice J x) :
    ∃ a b, Node I a b ∧ b ∉ I^2 ∧ x = a*b := by
  obtain ⟨d,hd⟩ := (Submodule.isPrincipal_iff _).mp (hs I hi.1)
  rw [Ideal.submodule_span_eq] at hd
  have hu : ¬ IsUnit d := by
    intro h
    have htop : ⊤ ≤ I := calc
      _ = I^2 := by rw [hd,Ideal.span_singleton_eq_top.mpr h]
      _ ≤ I := Ideal.pow_le_self (by decide)
    exact hi.1.ne_top (top_unique htop)
  obtain ⟨k,b,he,hb⟩ := exhaust hu hx
  have hn : k ≠ 0 := by
    intro hk
    apply hb
    apply Ideal.mem_span_singleton.mp
    rw [← hd]
    have hh := hi.2
    rwa [he,hk,pow_zero,one_mul] at hh
  have he' : Ideal.span {d^k} = I^(2*k) := by rw [pow_mul,hd,Ideal.span_singleton_pow]
  have hJ : b ∈ J := by
    have hh : x ∈ J := Ideal.pow_le_self (by decide : 2 ≠ 0) hj.2
    rw [he] at hh
    exact (hj.1.isPrime.mem_or_mem hh).resolve_left fun h =>
      hij (same_support hi.1 hj.1 he' h)
  have hi' : b ∈ I := by
    by_contra h
    have hcp : IsCoprime (d^k) b := by
      apply coprime_all
      intro K hk hk'
      rwa [← same_support hi.1 hk he' hk']
    rcases ha.2 _ _ he hcp with hu'|hu'
    · exact hu ((isUnit_pow_iff hn).mp hu')
    exact hj.1.ne_top (J.eq_top_of_isUnit_mem hJ hu')
  exact ⟨_,_,node_of_order hi.1 (by omega) he' hi' (by rwa [hd,Ideal.mem_span_singleton]),by rwa [hd,Ideal.mem_span_singleton],he⟩

lemma choose_c {J : Ideal R} (hi : I.IsMaximal) (hj : J.IsMaximal) (hne : I ≠ J) (x y : R) :
    ∃ c, c-x ∈ I^2 ∧ c-y ∈ J^2 := by
  have := hi
  have := hj
  have hs : I^2 ⊔ J^2 = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.mp (Ideal.isCoprime_of_isMaximal hne).pow
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp
    (show y-x ∈ I^2 ⊔ J^2 by rw [hs]; trivial)
  refine ⟨x+u,by simpa using hu,?_⟩
  convert (J^2).neg_mem hv using 1
  linear_combination he

lemma force_one {u c : R} (N : Node I a b)
    (h : c-(u+b) ∈ I^2) (h₀ : constantCoeff f = a*b) (h₁ : coeff 1 f = c-u)
    (hb : b ∉ I^2) : ¬ Irreducible f := by
  apply N.obstruct h₀
  · rw [h₁]
    convert I.add_mem (Ideal.pow_le_self (by decide : 2 ≠ 0) h) N.member using 1
    ring
  rw [h₁]
  intro hh
  apply hb
  convert (I^2).sub_mem hh h using 1
  ring

def OnlySigns (A : Type) [CommRing A] := ∀ u : A, IsUnit u → u=1 ∨ u= -1
def Criterion (x : R) := BaseSum x ∨ (AtomicBlock x ∧ Thin x)

lemma no_zero [IsDomain R] (hs : OnlySigns R) {x c : R}
    (bad : ∀ k : PowerSeries R, constantCoeff k = x →
      (coeff 1 k = c-1 ∨ coeff 1 k = c-(-1)) → ¬ Irreducible k)
    {g h : PowerSeries R} (hg : Irreducible g) (hh : Irreducible h)
    (h₀ : constantCoeff g + constantCoeff h = x) (h₁ : coeff 1 g + coeff 1 h = c) :
    constantCoeff g ≠ 0 := by
  intro he
  rw [he,zero_add] at h₀
  apply bad h h₀ _ hh
  rcases hs _ ((zero_const_iff he).mp hg) with hp|hp
  · exact .inl (by rw [← h₁,hp];ring)
  exact .inr (by rw [← h₁,hp];ring)

theorem scalar_necessary [IsDedekindDomain R] (hs : Squares R) (hu : OnlySigns R)
    {x : R} (hx : x ≠ 0) (h : ∀ c : R, SeriesSum (line x c)) : Criterion x := by
  by_cases hbase : BaseSum x
  · exact .inl hbase
  have ha : AtomicBlock x := by
    by_contra hn
    apply hbase
    simpa only [line,map_add,map_mul,constantCoeff_X,constantCoeff_C,mul_zero,add_zero] using
      need_base (h 0) (by simpa [line] using hn)
  refine .inr ⟨ha,?_⟩
  intro I J hi hj
  by_contra hne
  obtain ⟨a,b,hb,hb',he⟩ := choose_node hs hx ha hne hi hj
  obtain ⟨r,s,hs',hs'',he'⟩ := choose_node hs hx ha (Ne.symm hne) hj hi
  obtain ⟨c,hc,hc'⟩ := choose_c hi.1 hj.1 hne (1+b) (-1+s)
  have bad (k : PowerSeries R) (h₀ : constantCoeff k = x)
      (h₁ : coeff 1 k = c-1 ∨ coeff 1 k = c-(-1)) : ¬ Irreducible k := by
    rcases h₁ with hh|hh
    · exact force_one hb hc (h₀.trans he) hh hb'
    exact force_one hs' hc' (h₀.trans he') hh hs''
  obtain ⟨g,k,hg,hk,heq⟩ := h c
  have h₀ : constantCoeff g + constantCoeff k = x := by rw [← map_add,heq];simp [line]
  have h₁ : coeff 1 g + coeff 1 k = c := by rw [← map_add,heq];simp [line,coeff_C]
  exact hbase ⟨_,_,no_zero hu bad hg hk h₀ h₁,
    no_zero hu bad hk hg ((add_comm ..).trans h₀) ((add_comm ..).trans h₁),
    block_needed hg,block_needed hk,h₀⟩

lemma sign_loss [IsDomain R] (ha : AtomicBlock (constantCoeff f)) {t : R} (ht : IsUnit t)
    (hn : ¬ SeriesSum f) :
    ∃ I : Ideal R, Twice I (constantCoeff f) ∧ coeff 1 f - t ∈ I := by
  let g := C t * (X : PowerSeries R)
  have hg : Irreducible g := by
    rw [zero_const_iff (by simp [g])]
    simpa [g] using ht
  have h₀ : constantCoeff (f-g) = constantCoeff f := by simp [g]
  have h₁ : coeff 1 (f-g) = coeff 1 f - t := by simp [g]
  have hfail : ¬ Irreducible (f-g) := fun hh => hn ⟨g,f-g,hg,hh,by abel⟩
  have hnu : ¬ IsUnit (f-g) := by
    rw [isUnit_iff_constantCoeff,h₀]
    exact ha.1
  obtain ⟨u,v,he,hu,hv⟩ : ∃ u v : PowerSeries R, f-g = u*v ∧ ¬ IsUnit u ∧ ¬ IsUnit v := by
    by_contra! hbad
    exact hfail ⟨hnu,fun {u v} he => or_iff_not_imp_left.mpr (hbad u v he)⟩
  rw [isUnit_iff_constantCoeff] at hu hv
  rw [he,map_mul] at h₀
  have hc : ¬ IsCoprime (constantCoeff u) (constantCoeff v) := fun h =>
    hv ((ha.2 _ _ h₀.symm h).resolve_left hu)
  obtain ⟨I,hi,hu',hv'⟩ := missing hc
  refine ⟨I,⟨hi,by rw [← h₀,sq];exact Ideal.mul_mem_mul hu' hv'⟩,?_⟩
  rw [← h₁,he,coeff_one_mul]
  exact I.add_mem (I.mul_mem_left _ hv') (I.mul_mem_left _ hu')

lemma scalar_sufficient [IsDomain R] (hl : NonzeroLift R) (ht : (2:R) ≠ 0)
    (hu : UniqueOver (2:R)) (f : PowerSeries R) (hn : constantCoeff f ≠ 0)
    (h : Criterion (constantCoeff f)) : SeriesSum f := by
  rcases h with hb|⟨ha,hh⟩
  · exact hl _ hb
  by_contra hf
  obtain ⟨I,hi,h₁⟩ := sign_loss ha isUnit_one hf
  obtain ⟨J,hj,h₂⟩ := sign_loss ha isUnit_neg_one hf
  have he := hh _ _ hi hj
  subst J
  have h2 : (2:R) ∈ I := by
    convert I.sub_mem h₂ h₁ using 1
    ring
  exact hf (hl _ (double_base ht hu hn ha hi.1 (Ideal.pow_le_self (by decide : 2 ≠ 0) hi.2) h2))

theorem reduction [IsDedekindDomain R] (hl : NonzeroLift R) (hu : UniqueOver (2:R))
    (ht : (2:R) ≠ 0) (hs : Squares R) (hsg : OnlySigns R)
    (h0 : ∀ f : PowerSeries R, constantCoeff f = 0 → SeriesSum f) :
    (∀ f : PowerSeries R, SeriesSum f) ↔ ∀ x : R, x ≠ 0 → Criterion x := by
  refine ⟨fun h x hx => scalar_necessary hs hsg hx (fun c => h _),?_⟩
  intro h f
  by_cases hz : constantCoeff f = 0
  · exact h0 f hz
  exact scalar_sufficient hl ht hu f hz (h _ hz)

abbrev Order (m n : ℤ) := QuadraticAlgebra ℤ m n
abbrev A5 := Order (-5) 0

def iso5 : A5 ≃+* D5 where
  toFun x := ⟨x.re,x.im⟩
  invFun x := ⟨x.re,x.im⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    apply Zsqrtd.ext
    · rfl
    change x.re*y.im+x.im*y.re+0*x.im*y.im = x.re*y.im+x.im*y.re
    ring

lemma domA5 : IsDomain A5 := by
  apply QuadraticAlgebra.Int.isDomain_iff.mpr
  rintro ⟨x,h⟩
  have hh : (-20:ℤ) = x*x := h
  nlinarith [sq_nonneg x]

lemma ded5 : IsDedekindDomain D5 := by
  have := domain5
  have := finite5
  have hA : IsIntegrallyClosed A5 := by
    rw [QuadraticAlgebra.Int.isIntegrallyClosed_iff]
    change Int.IsFundamentalDiscr (-20)
    rw [Int.isFundamentalDiscr_iff_squarefree]
    norm_num
    rw [← Int.squarefree_natAbs]
    decide +kernel
  have := IsIntegrallyClosed.of_equiv iso5
  have : IsDedekindRing D5 := IsDedekindRing.mk
  exact IsDedekindDomain.mk

lemma ded35 : IsDedekindDomain D35 := by
  have := domain35
  have : Ring.HasFiniteQuotients D35 := .of_module_finite ℤ D35
  have hc : IsIntegrallyClosed D35 := by
    rw [QuadraticAlgebra.Int.isIntegrallyClosed_iff]
    change Int.IsFundamentalDiscr (-35)
    rw [Int.isFundamentalDiscr_iff_squarefree]
    norm_num
    rw [← Int.squarefree_natAbs]
    decide +kernel
  have : IsDedekindRing D35 := IsDedekindRing.mk
  exact IsDedekindDomain.mk

lemma signs5 : OnlySigns D5 := by
  intro u hu
  rw [← Zsqrtd.norm_eq_one_iff' (by decide),Zsqrtd.norm_def] at hu
  have hi : u.im = 0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h <;> nlinarith [sq_nonneg u.re]
  have hr : u.re = 1 ∨ u.re = -1 := by
    have h : (u.re-1)*(u.re+1) = 0 := by rw [hi] at hu; nlinarith
    rw [mul_eq_zero] at h
    omega
  rcases hr with h|h
  · exact .inl (Zsqrtd.ext h hi)
  · exact .inr (Zsqrtd.ext h hi)

lemma signs35 : OnlySigns D35 := by
  intro u hu
  have h := pos35 u
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit,Int.isUnit_iff] at hu
  have he : QuadraticAlgebra.norm u = 1 := by omega
  rw [QuadraticAlgebra.norm_def] at he
  have hi : u.im = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl|hl <;> nlinarith [sq_nonneg (2*u.re+u.im)]
  have hr : u.re = 1 ∨ u.re = -1 := by
    have h' : (u.re-1)*(u.re+1) = 0 := by rw [hi] at he; nlinarith
    rw [mul_eq_zero] at h'
    omega
  rcases hr with h'|h'
  · exact .inl (QuadraticAlgebra.ext h' hi)
  · exact .inr (QuadraticAlgebra.ext h' hi)

namespace Plane
open QuadraticAlgebra
def P (a : R) := Ideal.span {a}

lemma Pmem (x : R) : x ∈ P x := Ideal.mem_span_singleton_self x

lemma Pprod (x y : R) : P x*P y = P (x*y) := Ideal.span_singleton_mul_span_singleton _ _

lemma down [IsDomain R] {x : R} (hx : x ≠ 0) (h : (P x * I).IsPrincipal) :
    I.IsPrincipal := by
  obtain ⟨y,hy⟩ := (Submodule.isPrincipal_iff _).mp h
  rw [Ideal.submodule_span_eq] at hy
  have hm : y ∈ P x * I := by rw [hy];exact Pmem y
  obtain ⟨z,hz,rfl⟩ := Ideal.mem_span_singleton_mul.mp hm
  apply (Submodule.isPrincipal_iff _).mpr
  refine ⟨z,?_⟩
  rw [Ideal.submodule_span_eq]
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hz)
  intro w hw
  have h' : x*w ∈ P x * I := Ideal.mul_mem_mul (Pmem x) hw
  rw [hy,Ideal.mem_span_singleton] at h'
  obtain ⟨t,ht⟩ := h'
  rw [mul_assoc] at ht
  exact Ideal.mem_span_singleton.mpr ⟨t,mul_left_cancel₀ hx ht⟩

lemma up (x : R) (h : I.IsPrincipal) : (P x * I).IsPrincipal := by
  obtain ⟨y,hy⟩ := (Submodule.isPrincipal_iff _).mp h
  rw [Ideal.submodule_span_eq] at hy
  rw [hy,show (Ideal.span {y})=P y by rfl,Pprod]
  exact (Submodule.isPrincipal_iff _).mpr ⟨_,rfl⟩

variable {A B : ℤ}
abbrev T (A B : ℤ) := Order A B
def pt (A B : ℤ) (s t : ℤ) : T A B := ⟨s,t⟩

lemma mulpt (n r s : ℤ) :
    (n:T A B) * pt A B r s = pt A B (n*r) (n*s) := by
  apply QuadraticAlgebra.ext <;> simp [pt]

lemma subpt (x : T A B) (r s : ℤ) :
    x - pt A B r s = pt A B (x.re-r) (x.im-s) := rfl

lemma pt0 (s : ℤ) : pt A B s 0 = (s:T A B) := by
  apply QuadraticAlgebra.ext <;> simp [pt]

lemma pos {z : T A B} (hd : B^2+4*A < 0) (hz : z ≠ 0) :
    0 < QuadraticAlgebra.norm z := by
  rw [norm_def]
  by_cases h : z.im = 0
  · have hn : z.re ≠ 0 := fun he => hz (QuadraticAlgebra.ext he h)
    rw [h]
    nlinarith [sq_pos_of_ne_zero hn]
  nlinarith only [sq_nonneg (2*z.re+B*z.im),mul_neg_of_neg_of_pos hd (sq_pos_of_ne_zero h)]

structure Reduced (H : Ideal (T A B)) (N : ℤ) : Prop where
  gt : 0 < N
  has : (N:T A B) ∈ H
  least : ∀ z ∈ H, z ≠ 0 → N^2 ≤ QuadraticAlgebra.norm z

lemma reduce {K : Ideal (T A B)} (hk : K ≠ ⊥) (hd : B^2+4*A < 0) :
    ∃ (u : T A B) (N : ℤ), u ≠ 0 ∧ Reduced (P u*K) N := by
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  let q (n : ℤ) := ∃ z ∈ K, z ≠ 0 ∧ QuadraticAlgebra.norm z = n
  have hlo : ∃ b, ∀ n : ℤ, q n → b ≤ n := by
    refine ⟨0,?_⟩
    rintro n ⟨z,_,hz,rfl⟩
    exact (pos hd hz).le
  obtain ⟨n,⟨z,hz,hz',rfl⟩,hm⟩ := Int.exists_least_of_bdd hlo ⟨_,x,hx,hx',rfl⟩
  refine ⟨star z,_,by simpa using hz',pos hd hz',?_,?_⟩
  · have he : ((QuadraticAlgebra.norm z : ℤ) : T A B) = star z*z := by
      have ha := QuadraticAlgebra.algebraMap_norm_eq_mul_star z
      have hmap : algebraMap ℤ (T A B) (QuadraticAlgebra.norm z) =
          ((QuadraticAlgebra.norm z : ℤ) : T A B) := by
        simpa only [Int.cast_id] using map_intCast (algebraMap ℤ (T A B)) (QuadraticAlgebra.norm z)
      rw [hmap,mul_comm] at ha
      exact ha
    rw [he]
    exact Ideal.mul_mem_mul (Pmem _) hz
  · intro y hy hy'
    obtain ⟨v,hv,rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
    rw [map_mul,QuadraticAlgebra.norm_star,sq]
    exact mul_le_mul_of_nonneg_left (hm _ ⟨v,hv,right_ne_zero_of_mul hy',rfl⟩) (pos hd hz').le

variable {H : Ideal (T A B)} {N : ℤ}

lemma Reduced.real (h : Reduced H N) {z : ℤ} (hz : (z:T A B) ∈ H) : N ∣ z := by
  rw [Int.dvd_iff_emod_eq_zero]
  by_contra hn
  have hm : ((z % N:ℤ):T A B) ∈ H := by
    have he : z % N = z - (z/N)*N := by rw [mul_comm]; linarith [Int.emod_add_mul_ediv z N]
    rw [he,Int.cast_sub,Int.cast_mul]
    exact H.sub_mem hz (H.mul_mem_left _ h.has)
  have hn' : ((z % N:ℤ):T A B) ≠ 0 := by
    intro he
    have e := congrArg re he
    apply hn
    simpa only [re_intCast,Int.cast_id,re_zero] using e
  have hh := h.least _ hm hn'
  rw [norm_intCast,Int.cast_id] at hh
  nlinarith [Int.emod_lt_of_pos z h.gt,Int.emod_nonneg z h.gt.ne']

lemma Reduced.imag (h : Reduced H N) :
    ∃ r t : ℤ, 0 < t ∧ pt A B r t ∈ H ∧ ∀ z ∈ H, t ∣ z.im := by
  let q (i : ℤ) := 0 < i ∧ ∃ r : ℤ, pt A B r i ∈ H
  have hn : q N := by
    refine ⟨h.gt,0,?_⟩
    have he := H.mul_mem_right (pt A B 0 1) h.has
    simpa only [mulpt,mul_zero,mul_one] using he
  obtain ⟨t,⟨ht,r,hr⟩,hl⟩ := Int.exists_least_of_bdd
    (P:=q) ⟨0,fun _ h => h.1.le⟩ ⟨N,hn⟩
  refine ⟨r,t,ht,hr,?_⟩
  intro z hz
  rw [Int.dvd_iff_emod_eq_zero]
  by_contra he
  apply (Int.emod_lt_of_pos z.im ht).not_ge
  refine hl _ ⟨lt_of_le_of_ne (Int.emod_nonneg _ ht.ne') (Ne.symm he),z.re-z.im/t*r,?_⟩
  have hm := H.sub_mem hz (H.mul_mem_left ((z.im/t:ℤ):T A B) hr)
  rw [mulpt,subpt] at hm
  rwa [show z.im % t = z.im-z.im/t*t by rw [mul_comm];linarith [Int.emod_add_mul_ediv z.im t]]

lemma Reduced.basis (h : Reduced H N) :
    ∃ (D t u : ℤ), 0 < D ∧ 0 < t ∧ N=t*D ∧
      H = P (N:T A B) ⊔ P (pt A B (t*u) t) := by
  obtain ⟨r,t,ht,hr,hdiv⟩ := h.imag
  have hn : pt A B 0 N ∈ H := by
    simpa only [mulpt,mul_zero,mul_one] using H.mul_mem_right (pt A B 0 1) h.has
  obtain ⟨D,he⟩ : t ∣ N := hdiv _ hn
  have hd : 0 < D := pos_of_mul_pos_right (he ▸ h.gt : 0 < t*D) ht.le
  have hDr : N ∣ D*r := by
    apply h.real
    have hm := H.sub_mem (H.mul_mem_left (D:T A B) hr) hn
    rw [mulpt,subpt] at hm
    change pt A B (D*r-0) (D*t-N) ∈ H at hm
    rw [show (D*t-N:ℤ) = 0 by rw [mul_comm,← he,sub_self],sub_zero,pt0] at hm
    exact hm
  obtain ⟨u,hu⟩ := hDr
  have hu' : r=t*u := by
    apply mul_left_cancel₀ hd.ne'
    rw [hu,he]
    ring
  refine ⟨D,t,u,hd,ht,he,?_⟩
  rw [← hu']
  apply le_antisymm
  · intro z hz
    obtain ⟨k,hk⟩ := hdiv _ hz
    have hv := H.sub_mem hz (H.mul_mem_left (k:T A B) hr)
    rw [mulpt,subpt,show z.im-k*t=0 by rw [hk,mul_comm];ring,pt0] at hv
    have hw : z - (k:T A B)*pt A B r t ∈ P (N:T A B) := by
      rw [mulpt,subpt,show z.im-k*t=0 by rw [hk,mul_comm];ring,pt0]
      exact Ideal.mem_span_singleton.mpr (map_dvd (Int.castRingHom _) (h.real hv))
    exact Submodule.mem_sup.mpr ⟨_,hw,_,(P (pt A B r t)).mul_mem_left (k:T A B) (Pmem _),
      sub_add_cancel ..⟩
  exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr h.has)
    ((Ideal.span_singleton_le_iff_mem _).mpr hr)

def J (A B D u : ℤ) : Ideal (T A B) := P (D:T A B) ⊔ P (pt A B u 1)

lemma J_left (u : ℤ) {D : ℤ} : (D:T A B) ∈ J A B D u :=
  (le_sup_left : P (D:T A B) ≤ J A B D u) (Pmem _)

lemma J_right (D : ℤ) {u : ℤ} : pt A B u 1 ∈ J A B D u :=
  (le_sup_right : P (pt A B u 1) ≤ J A B D u) (Pmem _)

lemma J_shift {D u v : ℤ} (hd : D ∣ v-u) : pt A B v 1 ∈ J A B D u := by
  have he : pt A B v 1 = (((v-u:ℤ):T A B)) + pt A B u 1 := by
    apply QuadraticAlgebra.ext <;> simp [pt]
  rw [he]
  exact (J A B D u).add_mem
    ((J A B D u).mem_of_dvd (map_dvd (Int.castRingHom _) hd) (J_left _)) (J_right _)

lemma J_mod (A B D u : ℤ) : J A B D u = J A B D (u % D) := by
  have h : D ∣ u-u%D := ⟨u/D,by linarith [Int.emod_add_mul_ediv u D]⟩
  exact le_antisymm (sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr (J_shift h)))
    (sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr (J_shift (by
      rw [← neg_sub]; exact dvd_neg.mpr h))))

lemma center (u B : ℤ) {D : ℤ} (hd : 0 < D) :
    ∃ v : ℤ, D ∣ v-u ∧ -D ≤ 2*v+B ∧ 2*v+B ≤ D := by
  let k := (2*u+B+D)/(2*D)
  have h1 := Int.emod_add_mul_ediv (2*u+B+D) (2*D)
  have h2 := Int.emod_nonneg (2*u+B+D) (by omega : 2*D ≠ 0)
  have h3 := Int.emod_lt_of_pos (2*u+B+D) (by omega : 0 < 2*D)
  refine ⟨u-D*k,⟨-k,by ring⟩,?_,?_⟩ <;> unfold k <;> linarith

lemma Reduced.position (h : Reduced H N) :
    ∃ D t u : ℤ, 0 < D ∧ 0 < t ∧ 3*D^2 ≤ -(B^2+4*A) ∧
      H = P (t:T A B)*J A B D u := by
  obtain ⟨D,t,u,hd,ht,hN,hh⟩ := h.basis
  have he : H = P (t:T A B)*J A B D u := by
    rw [hh,J,Ideal.mul_sup,Pprod,Pprod,hN,Int.cast_mul,mulpt,mul_one]
  refine ⟨D,t,u,hd,ht,?_,he⟩
  obtain ⟨v,hv,hl,hr⟩ := center u B hd
  have hm : (t:T A B)*pt A B v 1 ∈ H := by
    rw [he]
    exact Ideal.mul_mem_mul (Pmem _) (J_shift hv)
  have hn : (t:T A B)*pt A B v 1 ≠ 0 := by
    intro hz
    have h' := congrArg im hz
    simp [pt] at h'
    omega
  have hq := h.least _ hm hn
  rw [hN,mul_pow,map_mul,norm_intCast,Int.cast_id] at hq
  have hb := le_of_mul_le_mul_left hq (sq_pos_of_pos ht)
  rw [norm_def] at hb
  change D^2 ≤ v*v+B*v*1-A*1*1 at hb
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

lemma all_squares [IsDomain (T A B)] (hd : B^2+4*A < 0)
    (h : ∀ D u : ℤ, 0 < D → 3*D^2 ≤ -(B^2+4*A) → 0 ≤ u → u < D →
      (J A B D u ^ 2).IsPrincipal) (K : Ideal (T A B)) : (K^2).IsPrincipal := by
  by_cases hK : K = ⊥
  · rw [hK,sq,Ideal.bot_mul]
    exact (Submodule.isPrincipal_iff _).mpr ⟨0,by simp⟩
  obtain ⟨z,N,hz,hr⟩ := reduce hK hd
  obtain ⟨D,t,u,hD,_,hB,he⟩ := hr.position
  apply down (pow_ne_zero 2 hz)
  rw [P,← Ideal.span_singleton_pow,← mul_pow,show Ideal.span {z}=P z by rfl,he,
    mul_pow,J_mod A B D u]
  unfold P
  rw [Ideal.span_singleton_pow]
  exact up _ (h _ _ hD hB (Int.emod_nonneg _ hD.ne') (Int.emod_lt_of_pos _ hD))

lemma small_top (x y u v : R) (h : u*x+v*y=1) : ((P x ⊔ P y)^2).IsPrincipal := by
  have he : P x ⊔ P y = ⊤ := Ideal.isCoprime_iff_sup_eq.mp
    ((Ideal.isCoprime_span_singleton_iff _ _).mpr ⟨u,v,h⟩)
  rw [he,sq,Ideal.mul_top]
  exact (Submodule.isPrincipal_iff _).mpr ⟨1,by simp⟩

lemma small_sq (x y z u v w i j k : R) (ha : x*x = z*u)
    (hb : x*y = z*v) (hc : y*y = z*w) (hd : i*(x*x)+j*(x*y)+k*(y*y)=z) :
    ((P x ⊔ P y)^2).IsPrincipal := by
  have he : (P x ⊔ P y)^2 = P (x*x) ⊔ P (x*y) ⊔ P (y*y) := by
    rw [sq,Ideal.sup_mul,Ideal.mul_sup,Ideal.mul_sup,Pprod,Pprod,Pprod,Pprod,
      mul_comm y x,← sup_assoc,sup_assoc (P (x*x)) (P (x*y)) (P (x*y)),sup_idem]
  apply (Submodule.isPrincipal_iff _).mpr
  refine ⟨z,?_⟩
  rw [he,Ideal.submodule_span_eq]
  refine le_antisymm (sup_le (sup_le ?_ ?_) ?_) ?_
  · exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨_,ha⟩)
  · exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨_,hb⟩)
  · exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨_,hc⟩)
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    let L := P (x*x) ⊔ P (x*y) ⊔ P (y*y)
    rw [← hd]
    exact L.add_mem (L.add_mem
      (L.mul_mem_left i ((show P (x*x) ≤ L from le_sup_left.trans le_sup_left) (Pmem _)))
      (L.mul_mem_left j ((show P (x*y) ≤ L from le_sup_right.trans le_sup_left) (Pmem _))))
      (L.mul_mem_left k ((show P (y*y) ≤ L from le_sup_right) (Pmem _)))

lemma one_top (A B u : ℤ) : (J A B 1 u ^ 2).IsPrincipal := by
  apply small_top _ _ 1 0
  simp

lemma all5 (K : Ideal A5) : (K^2).IsPrincipal := by
  have := domA5
  apply all_squares (by decide) _ K
  intro D u hd hb hl hr
  have h2 : D ≤ 2 := by nlinarith
  interval_cases D
  · exact one_top ..
  interval_cases u
  · exact small_top _ _ 3 ⟨0,1⟩ (by decide)
  · exact small_sq _ _ 2 2 ⟨1,1⟩ ⟨-2,1⟩ (-1) 1 (-1) (by decide) (by decide)
      (by decide) (by decide)

lemma all35 (K : Ideal D35) : (K^2).IsPrincipal := by
  have := domain35
  apply all_squares (by decide) _ K
  intro D u hd hb hl hr
  have h3 : D ≤ 3 := by nlinarith
  interval_cases D
  · exact one_top ..
  · interval_cases u
    · exact small_top _ _ (-4) ⟨1,-1⟩ (by decide)
    · exact small_top _ _ (-5) ⟨2,-1⟩ (by decide)
  interval_cases u
  · exact small_sq _ _ ⟨0,1⟩ ⟨1,-1⟩ 3 ⟨0,1⟩ 1 0 1 (by decide) (by decide)
      (by decide) (by decide)
  · exact small_top _ _ 4 ⟨-2,1⟩ (by decide)
  · have he := (J_mod (-9) 1 3 (-1)).symm
    rw [show (-1:ℤ) % 3 = 2 by decide] at he
    rw [he]
    exact small_sq _ _ ⟨-1,1⟩ ⟨0,-1⟩ 3 ⟨-1,1⟩ (-1) 0 (-1) (by decide) (by decide)
      (by decide) (by decide)

end Plane

theorem squares5 (K : Ideal D5) : (K^2).IsPrincipal := by
  have hh := Plane.all5 (Ideal.comap iso5 K)
  obtain ⟨x,hx⟩ := (Submodule.isPrincipal_iff _).mp hh
  rw [Ideal.submodule_span_eq] at hx
  have he := congrArg (Ideal.map iso5) hx
  rw [Ideal.map_pow,Ideal.map_comap_of_surjective iso5 iso5.surjective,
    Ideal.map_span,Set.image_singleton] at he
  exact (Submodule.isPrincipal_iff _).mpr ⟨iso5 x,he⟩

lemma zero5 (f : PowerSeries D5) (h : constantCoeff f = 0) : SeriesSum f := by
  exact Grid.square5 f (by simp [h]) (by simp [h])

lemma zero35 (f : PowerSeries D35) (h : constantCoeff f = 0) : SeriesSum f := by
  exact Grid.square35 f (by simp [h]) (by simp [h])

theorem base5_iff :
    (∀ f : PowerSeries D5, SeriesSum f) ↔ ∀ x : D5, x ≠ 0 → Criterion x := by
  have := ded5
  exact reduction of_base5 two5 (by decide) (fun I _ => squares5 I) signs5 zero5

theorem base35_iff :
    (∀ f : PowerSeries D35, SeriesSum f) ↔ ∀ x : D35, x ≠ 0 → Criterion x := by
  have := ded35
  exact reduction of_base35 two35 (by decide) (fun I _ => Plane.all35 I) signs35 zero35

def Linked (x : R) : Prop :=
  ¬ IsUnit x ∧ ∀ a b : R, a ∣ x → b ∣ x → IsCoprime a b → IsUnit a ∨ IsUnit b

lemma Linked.block {x : R} (h : Linked x) : AtomicBlock x := by
  refine ⟨h.1,?_⟩
  intro a b he
  exact h.2 _ _ ⟨b,he⟩ ⟨a,he.trans (mul_comm ..)⟩

lemma sq_generator (hs : Squares R) {x : R} (hi : Twice I x) :
    ∃ d : R, Ideal.span {d} = I^2 ∧ ¬ IsUnit d ∧ d ∣ x := by
  obtain ⟨d,hd⟩ := (Submodule.isPrincipal_iff _).mp (hs I hi.1)
  rw [Ideal.submodule_span_eq] at hd
  refine ⟨d,hd.symm,?_,Ideal.mem_span_singleton.mp (hd ▸ hi.2 : x ∈ Ideal.span {d})⟩
  intro hu
  have hh := Ideal.pow_le_self (I:=I) (by decide : 2 ≠ 0)
  rw [hd,Ideal.span_singleton_eq_top.mpr hu] at hh
  exact hi.1.ne_top (top_unique hh)

lemma Linked.thin {x : R} (h : Linked x) (hs : Squares R) : Thin x := by
  intro I J hi hj
  by_contra hne
  obtain ⟨a,he,ha,hd⟩ := sq_generator hs hi
  obtain ⟨b,he',hb,hd'⟩ := sq_generator hs hj
  have := hi.1
  have := hj.1
  have hc : IsCoprime a b := by
    rw [← Ideal.isCoprime_span_singleton_iff,he,he']
    exact (Ideal.isCoprime_of_isMaximal hne).pow
  exact hb ((h.2 _ _ hd hd' hc).resolve_left ha)

lemma repeat_factor {x a b : R} (h : AtomicBlock x) (ha : ¬ IsUnit a) (hb : ¬ IsUnit b)
    (h₁ : a ∣ x) (h₂ : b ∣ x) (hc : IsCoprime a b) :
    ∃ I : Ideal R, Twice I x ∧ a ∈ I := by
  obtain ⟨s,he⟩ := h₁
  have hs : ¬ IsUnit s :=
    fun hu => hb (isUnit_of_dvd_unit (hc.symm.dvd_of_dvd_mul_left (he ▸ h₂ : b ∣ a*s)) hu)
  have hn : ¬ IsCoprime a s := fun ht => hs ((h.2 _ _ he ht).resolve_left ha)
  obtain ⟨I,hi,hm,hn⟩ := missing hn
  exact ⟨I,⟨hi,by rw [he,sq];exact Ideal.mul_mem_mul hm hn⟩,hm⟩

lemma linked_iff (hs : Squares R) (x : R) : Linked x ↔ AtomicBlock x ∧ Thin x := by
  refine ⟨fun h => ⟨h.block,h.thin hs⟩,?_⟩
  rintro ⟨ha,ht⟩
  refine ⟨ha.1,?_⟩
  intro a b h₁ h₂ hc
  by_contra! hn
  obtain ⟨I,hi,hi'⟩ := repeat_factor ha hn.1 hn.2 h₁ h₂ hc
  obtain ⟨J,hj,hj'⟩ := repeat_factor ha hn.2 hn.1 h₂ h₁ hc.symm
  have he := ht _ _ hi hj
  subst J
  obtain ⟨s,t,he⟩ := hc
  apply (Ideal.isMaximal_iff.mp hi.1).1
  rw [← he]
  exact I.add_mem (I.mul_mem_left _ hi') (I.mul_mem_left _ hj')

def Arithmetic (x : R) := BaseSum x ∨ Linked x

theorem fiber [IsDedekindDomain R] (hl : NonzeroLift R) (hu : UniqueOver (2:R))
    (ht : (2:R) ≠ 0) (hs : Squares R) (hsg : OnlySigns R) {x : R} (hx : x ≠ 0) :
    (∀ f : PowerSeries R, constantCoeff f = x → SeriesSum f) ↔ Arithmetic x := by
  rw [Arithmetic,linked_iff hs]
  refine ⟨fun h => scalar_necessary hs hsg hx (fun c => h (line x c) (by simp [line])),?_⟩
  intro h f he
  exact scalar_sufficient hl ht hu f (he ▸ hx) (by rw [he];exact h)

theorem fiber5 {x : D5} (hx : x ≠ 0) :
    (∀ f : PowerSeries D5, constantCoeff f = x → SeriesSum f) ↔ Arithmetic x := by
  have := ded5
  exact fiber of_base5 two5 (by decide) (fun I _ => squares5 I) signs5 hx

theorem fiber35 {x : D35} (hx : x ≠ 0) :
    (∀ f : PowerSeries D35, constantCoeff f = x → SeriesSum f) ↔ Arithmetic x := by
  have := ded35
  exact fiber of_base35 two35 (by decide) (fun I _ => Plane.all35 I) signs35 hx

theorem arithmetic5 :
    (∀ f : PowerSeries D5, SeriesSum f) ↔
      ∀ x : D5, x ≠ 0 → Arithmetic x := by
  rw [base5_iff]
  simp only [Criterion,Arithmetic,linked_iff (R:=D5) (fun I _ => squares5 I)]

theorem arithmetic35 :
    (∀ f : PowerSeries D35, SeriesSum f) ↔
      ∀ x : D35, x ≠ 0 → Arithmetic x := by
  rw [base35_iff]
  simp only [Criterion,Arithmetic,linked_iff (R:=D35) (fun I _ => Plane.all35 I)]

namespace Lines

def form (A B x y : ℤ) : ℤ := x^2+B*x*y-A*y^2
def cop6 (n : ℤ) : Prop := ¬ (2:ℤ) ∣ n ∧ ¬ (3:ℤ) ∣ n
instance (n : ℤ) : Decidable (cop6 n) := by unfold cop6; infer_instance

def options5 : List (ℤ × ℤ × ℤ) :=
  [(0,-1,1),(1,-3,2),(0,-5,1),(-1,-3,2),(2,-3,1),(-2,-3,1),(3,-1,2),(3,-5,2)]

def options35 : List (ℤ × ℤ × ℤ) :=
  [(1,-3,1),(2,-3,1),(1,-2,1),(-1,-4,1),(1,-5,1),(-1,-3,1),(-1,-1,1),(-2,-3,1)]

def optionOK (A B x y r d e : ℤ) : Prop :=
  (e = 1 ∨ e = 2) ∧ d ≠ 0 ∧ |d| ≤ 5 ∧ e ∣ form A B r d ∧
  cop6 (form A B r d / e) ∧ cop6 (form A B (x-r) (y-d))

instance (A B x y r d e : ℤ) : Decidable (optionOK A B x y r d e) := by
  unfold optionOK;infer_instance

def tables (A B : ℤ) (s : List (ℤ × ℤ × ℤ)) :=
  ∀ i j : Fin 6, s.any (fun p =>
    decide (optionOK A B i.val j.val p.1 p.2.1 p.2.2) &&
    decide (optionOK A B i.val j.val p.1 (p.2.1+6) p.2.2)) = true

lemma good5 : tables (-5) 0 options5 := by unfold tables;decide +kernel
lemma good35 : tables (-9) 1 options35 := by unfold tables;decide +kernel

lemma cop6_change {m n : ℤ} (h : m ≡ n [ZMOD 6]) (hc : cop6 m) : cop6 n := by
  exact ⟨mt (h.of_dvd (by decide : (2:ℤ) ∣ 6)).dvd_iff.mpr hc.1,
    mt (h.of_dvd (by decide : (3:ℤ) ∣ 6)).dvd_iff.mpr hc.2⟩

lemma change (A B : ℤ) {x y x' y' r d e : ℤ} (hx : x ≡ x' [ZMOD 6])
    (hy : y ≡ y' [ZMOD 6]) (h : optionOK A B x y r d e) : optionOK A B x' y' r d e := by
  obtain ⟨he,hd,hb,hdv,h₁,h₂⟩ := h
  refine ⟨he,hd,hb,hdv,h₁,cop6_change ?_ h₂⟩
  have ha := hx.sub (Int.ModEq.refl r)
  have hc := hy.sub (Int.ModEq.refl d)
  exact ((ha.pow 2).add ((ha.mul_left B).mul hc)).sub ((hc.pow 2).mul_left A)

lemma small_rep (x : ℤ) : ∃ i : Fin 6, (i.val:ℤ) ≡ x [ZMOD 6] := by
  refine ⟨⟨(x % 6).toNat,by omega⟩,?_⟩
  change (↑(x % 6).toNat:ℤ) % 6 = x % 6
  omega

lemma choose_seed {A B : ℤ} {s : List (ℤ × ℤ × ℤ)} (ht : tables A B s) (x y : ℤ) :
    ∃ r d e, optionOK A B x y r d e ∧ y-d ≠ 0 := by
  obtain ⟨i,hi⟩ := small_rep x
  obtain ⟨j,hj⟩ := small_rep y
  obtain ⟨⟨r,d,e⟩,_,he⟩ := List.any_eq_true.mp (ht i j)
  rcases Bool.and_eq_true_iff.mp he with ⟨h₁,h₂⟩
  by_cases hd : y = d
  · exact ⟨r,d+6,e,change _ _ hi hj (of_decide_eq_true h₂),by omega⟩
  exact ⟨r,d,e,change _ _ hi hj (of_decide_eq_true h₁),by omega⟩

structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ

def Quad.eval (f : Quad) (t : ℤ) := f.a*t^2+f.b*t+f.c
def Quad.disc (f : Quad) := f.b^2-4*f.a*f.c

def fstQ (A B r d e : ℤ) : Quad := ⟨e,2*r+B*d,form A B r d/e⟩
def sndQ (A B s v e : ℤ) : Quad := ⟨e^2,-e*(2*s+B*v),form A B s v⟩

lemma first_norm {A B r d e : ℤ} (h : e ∣ form A B r d) (t : ℤ) :
    form A B (r+e*t) d = e*(fstQ A B r d e).eval t := by
  have he := Int.ediv_mul_cancel h
  simp only [fstQ,Quad.eval]
  unfold form at *
  linear_combination -he

lemma second_norm (A B s v e t : ℤ) :
    form A B (s-e*t) v = (sndQ A B s v e).eval t := by
  unfold sndQ Quad.eval form
  ring

lemma first_disc {A B r d e : ℤ} (h : e ∣ form A B r d) :
    (fstQ A B r d e).disc = (B^2+4*A)*d^2 := by
  have he := Int.ediv_mul_cancel h
  simp only [fstQ,Quad.disc]
  unfold form at *
  linear_combination -4*he

lemma second_disc (A B s v e : ℤ) :
    (sndQ A B s v e).disc = (B^2+4*A)*(e*v)^2 := by
  simp only [sndQ,Quad.disc,form]
  ring

def val (f g : Quad) (t : ℤ) := f.eval t * g.eval t

lemma fourth (f g : Quad) : val f g 4 - 4*val f g 3 + 6*val f g 2 - 4*val f g 1 +
    val f g 0 = 24*f.a*g.a := by
  unfold val Quad.eval
  ring

def Free (f g : Quad) := ∀ p : ℕ, p.Prime →
  ∃ t : ℤ, 0 ≤ t ∧ t ≤ 4 ∧ ¬ (p:ℤ) ∣ val f g t

lemma no_fixed {f g : Quad} (ha : f.a=1 ∨ f.a=2) (hb : g.a=f.a^2)
    (hf : cop6 f.c) (hg : cop6 g.c) : Free f g := by
  intro p hp
  by_contra! hn
  have h0 := hn 0 le_rfl (by decide)
  simp only [val,Quad.eval,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,zero_add] at h0
  have hpi := Int.prime_iff_natAbs_prime.mpr (by simpa using hp : (p:ℤ).natAbs.Prime)
  have h₂ : (p:ℤ) ≠ 2 := by
    intro he
    rcases hpi.dvd_or_dvd h0 with h|h
    · exact hf.1 (he ▸ h)
    exact hg.1 (he ▸ h)
  have h₃ : (p:ℤ) ≠ 3 := by
    intro he
    rcases hpi.dvd_or_dvd h0 with h|h
    · exact hf.2 (he ▸ h)
    exact hg.2 (he ▸ h)
  have hd : (p:ℤ) ∣ 24*f.a*g.a := by
    rw [← fourth]
    exact dvd_add (dvd_sub (dvd_add (dvd_sub (hn _ (by decide) (by decide))
      (dvd_mul_of_dvd_right (hn _ (by decide) (by decide)) _))
      (dvd_mul_of_dvd_right (hn _ (by decide) (by decide)) _))
      (dvd_mul_of_dvd_right (hn _ (by decide) (by decide)) _)) (hn _ (by decide) (by decide))
  have hnd : ¬ p ∣ 2 ∧ ¬ p ∣ 3 := by
    have h2 := Nat.dvd_prime Nat.prime_two (m:=p)
    have h3 := Nat.dvd_prime Nat.prime_three (m:=p)
    have := hp.ne_one
    omega
  have hc : (p:ℤ) ∣ 2^6 * 3 := by
    apply hd.trans
    rw [hb]
    rcases ha with he|he <;> rw [he] <;> decide
  have h1 : p ∣ 2^6 * 3 := by exact_mod_cast hc
  exact (hp.dvd_mul.mp h1).elim (fun h => hnd.1 (hp.dvd_of_dvd_pow h)) hnd.2

lemma poly_congr {p x y : ℤ} (he : x ≡ y [ZMOD p]) (f : Quad) :
    f.eval x ≡ f.eval y [ZMOD p] :=
  (((he.pow 2).mul_left _).add (he.mul_left _)).add (Int.ModEq.refl _)

theorem progression {f g : Quad} (hf : Free f g) (m : ℕ) (hm : 0 < m) :
    ∃ t : ℕ, t < m ∧ ∀ k : ℤ, Nat.Coprime m (val f g (t + m*k)).natAbs := by
  classical
  have hall (p : ℕ) : ∃ r : ℕ, p.Prime → ¬ (p:ℤ) ∣ val f g r := by
    by_cases h : p.Prime
    · obtain ⟨r,hr,_,hn⟩ := hf p h
      exact ⟨r.toNat,fun _ => by rwa [Int.toNat_of_nonneg hr]⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose a ha using hall
  let l := m.primeFactors
  have h₀ : ∀ p ∈ l, id p ≠ 0 := fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hc : (l : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun _ hp _ hq he => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr he
  obtain ⟨t,ht⟩ := Nat.chineseRemainderOfFinset a id l h₀ hc
  refine ⟨t % m,Nat.mod_lt _ hm,?_⟩
  intro k
  apply Nat.coprime_of_dvd
  intro p hp hd hh
  have h₁ : (t:ℤ) ≡ ↑(a p) [ZMOD p] :=
    Int.natCast_modEq_iff.mpr (ht p (Nat.mem_primeFactors.mpr ⟨hp,hd,hm.ne'⟩))
  have h₂ : (↑(t % m):ℤ) + m*k ≡ t [ZMOD p] := by
    apply Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hd)
    rw [Int.modEq_iff_dvd]
    refine ⟨((t/m:ℕ):ℤ)-k,?_⟩
    have hc' : ((t % m : ℕ):ℤ) + m * ((t/m:ℕ):ℤ) = t := by
      exact_mod_cast Nat.mod_add_div t m
    linear_combination -hc'
  have hx := h₂.trans h₁
  exact ha p hp (((poly_congr hx f).mul (poly_congr hx g)).dvd_iff.mp
    (Int.ofNat_dvd_left.mpr hh))

structure Ready (f g : Quad) : Prop where
  lead : f.a = 1 ∨ f.a = 2
  next : g.a = f.a^2
  neg₁ : f.disc < 0
  neg₂ : g.disc < 0
  free : Free f g

lemma Ready.positive {f g : Quad} (h : Ready f g) (t : ℤ) :
    0 < f.eval t ∧ 0 < g.eval t := by
  have hpos {q : Quad} (ha : 0 < q.a) (hd : q.disc < 0) : 0 < q.eval t := by
    have he : 4*q.a*q.eval t = (2*q.a*t+q.b)^2 - q.disc := by
      unfold Quad.disc Quad.eval
      ring
    exact pos_of_mul_pos_right (by rw [he]; linarith [sq_nonneg (2*q.a*t+q.b)]) (by positivity)
  have ha : 0 < f.a := by rcases h.lead with ha|ha <;> omega
  exact ⟨hpos ha h.neg₁,hpos (by rw [h.next];positivity) h.neg₂⟩

lemma option_ready {A B x y r d e : ℤ} (hd : B^2+4*A < 0)
    (h : optionOK A B x y r d e) (hy : y-d ≠ 0) :
    Ready (fstQ A B r d e) (sndQ A B (x-r) (y-d) e) := by
  obtain ⟨he,hd',_,hv,h₁,h₂⟩ := h
  refine ⟨he,rfl,?_,?_,no_fixed he rfl h₁ h₂⟩
  · rw [first_disc hv]
    exact mul_neg_of_neg_of_pos hd (sq_pos_of_ne_zero hd')
  rw [second_disc]
  exact mul_neg_of_neg_of_pos hd (sq_pos_of_ne_zero (mul_ne_zero (by omega) hy))

def Profiles (A B x y : ℤ) (f g : Quad) :=
  Ready f g ∧ ∃ r d e, |d| ≤ 5 ∧ d ≠ 0 ∧ y-d ≠ 0 ∧
    f=fstQ A B r d e ∧ g=sndQ A B (x-r) (y-d) e ∧ e ∣ form A B r d

def Hit (f g : Quad) :=
  ∃ t : ℤ, Pass (f.a*f.eval t).natAbs ∧ Pass (g.eval t).natAbs

def PairProblem (A B : ℤ) :=
  ∀ x y : ℤ, ∃ f g, Profiles A B x y f g ∧ Hit f g

lemma pair_from_primes {f g : Quad} (h : Ready f g) {t : ℤ} (hf : (f.eval t).natAbs.Prime)
    (hg : (g.eval t).natAbs.Prime) : Hit f g := by
  refine ⟨t,?_,Or.inl hg⟩
  rw [Int.natAbs_mul]
  rcases h.lead with he|he
  · rw [he,Int.natAbs_one,one_mul]
    exact .inl hf
  · rw [he,show (2:ℤ).natAbs = 2 by decide]
    right
    rw [(Nat.minFac_eq_two_iff _).mpr (dvd_mul_right _ _),Nat.mul_div_cancel_left _
      (by decide : 0 < 2)]
    exact ⟨.inl rfl,hf⟩

theorem admissible {A B : ℤ} {s : List (ℤ × ℤ × ℤ)}
    (hΔ : B^2+4*A < 0) (ht : tables A B s) (x y : ℤ) :
    ∃ f g, Profiles A B x y f g ∧
      ∀ m : ℕ, 0 < m → ∃ t : ℕ, t < m ∧ ∀ k : ℤ, Nat.Coprime m (val f g (t + m*k)).natAbs := by
  obtain ⟨r,d,e,ho,hy⟩ := choose_seed ht x y
  have h := option_ready hΔ ho hy
  exact ⟨_,_,⟨h,r,d,e,ho.2.2.1,ho.2.1,hy,rfl,rfl,ho.2.2.2.1⟩,progression h.free⟩

theorem local5 (x y : ℤ) :
    ∃ f g, Profiles (-5) 0 x y f g ∧
      ∀ m : ℕ, 0 < m → ∃ t : ℕ, t < m ∧ ∀ k : ℤ, Nat.Coprime m (val f g (t + m*k)).natAbs :=
  admissible (by decide) good5 x y

theorem local35 (x y : ℤ) :
    ∃ f g, Profiles (-9) 1 x y f g ∧
      ∀ m : ℕ, 0 < m → ∃ t : ℕ, t < m ∧ ∀ k : ℤ, Nat.Coprime m (val f g (t + m*k)).natAbs :=
  admissible (by decide) good35 x y

lemma values {A B x y : ℤ} (h : PairProblem A B) :
    ∃ i d : ℤ, |d| ≤ 5 ∧ Pass (form A B i d).natAbs ∧ Pass (form A B (x-i) (y-d)).natAbs := by
  obtain ⟨f,g,⟨_,r,d,e,hb,_,_,rfl,rfl,hd⟩,t,hf,hg⟩ := h x y
  refine ⟨r+e*t,d,hb,?_,?_⟩
  · rw [first_norm hd]
    exact hf
  rw [show x-(r+e*t)=x-r-e*t by ring,second_norm]
  exact hg

theorem via_pair5 (h : PairProblem (-5) 0) (f : PowerSeries D5) : SeriesSum f := by
  let x := constantCoeff f
  apply of_base5
  apply by_norm measure5
  obtain ⟨i,d,_,ha,hb⟩ := values (x:=x.re) (y:=x.im) h
  refine ⟨⟨i,d⟩,?_,?_⟩
  · change Pass (Zsqrtd.norm (⟨i,d⟩:D5)).natAbs
    simpa [form,Zsqrtd.norm_def,pow_two,mul_assoc] using ha
  change Pass (Zsqrtd.norm (x-(⟨i,d⟩:D5))).natAbs
  simpa [form,Zsqrtd.norm_def,pow_two,mul_assoc] using hb

theorem via_pair35 (h : PairProblem (-9) 1) (f : PowerSeries D35) : SeriesSum f := by
  let x := constantCoeff f
  apply of_base35
  apply by_norm measure35
  obtain ⟨i,d,_,ha,hb⟩ := values (x:=x.re) (y:=x.im) h
  refine ⟨⟨i,d⟩,?_,?_⟩
  · change Pass (QuadraticAlgebra.norm (⟨i,d⟩:D35)).natAbs
    simpa [form,QuadraticAlgebra.norm_def,pow_two,mul_assoc] using ha
  change Pass (QuadraticAlgebra.norm (x-(⟨i,d⟩:D35))).natAbs
  simpa [form,QuadraticAlgebra.norm_def,pow_two,mul_assoc] using hb

end Lines

namespace Primitive
def Clean (x : R) := ∀ p : ℕ, p.Prime → ¬ (p:R) ∣ x
def Conjugate [StarRing R] (M : Measure R) := ∀ a : R, (M.N a:R) = a * star a

lemma conj5 : Conjugate measure5 := by
  intro a
  change (a.norm.natAbs:D5) = _
  rw [← Zsqrtd.norm_eq_mul_conj]
  have h := Zsqrtd.norm_nonneg (by decide) a
  rw [← Int.cast_natCast,show (a.norm.natAbs:ℤ) = a.norm by omega]

lemma conj35 : Conjugate measure35 := by
  intro a
  have ht := QuadraticAlgebra.algebraMap_norm_eq_mul_star a
  have he : algebraMap ℤ D35 (QuadraticAlgebra.norm a) = ((QuadraticAlgebra.norm a:ℤ):D35) := by
    simpa only [Int.cast_id] using map_intCast (algebraMap ℤ D35) (QuadraticAlgebra.norm a)
  rw [he] at ht
  change ((QuadraticAlgebra.norm a).natAbs:D35) = _
  rw [← ht,← Int.cast_natCast,show ((QuadraticAlgebra.norm a).natAbs:ℤ) = QuadraticAlgebra.norm a by have := pos35 a; omega]

lemma norm_dvd (M : Measure R) {x a : R} (ha : a ∣ x) : M.N a ∣ M.N x := by
  obtain ⟨u,rfl⟩ := ha
  rw [M.prod]
  exact dvd_mul_right _ _

lemma common [StarRing R] {M : Measure R} (hm : Conjugate M) {a x : R} {p : ℕ}
    (ha : a ∣ x) (hp : p ∣ M.N a) : (p:R) ∣ star a * x := by
  obtain ⟨u,rfl⟩ := ha
  have hd : (p:R) ∣ (M.N a:R) := Nat.cast_dvd_cast hp
  rw [hm a] at hd
  rw [← mul_assoc,mul_comm (star a) a]
  exact dvd_mul_of_dvd_left hd u

lemma apart [StarRing R] {M : Measure R} (hm : Conjugate M) {a b x : R}
    (hx : Clean x) (ha : a ∣ x) (hb : b ∣ x) (hc : IsCoprime a b) :
    Nat.Coprime (M.N a) (M.N b) := by
  by_contra hn
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  obtain ⟨u,v,he⟩ := hc
  apply hx p hp
  have h : x = star u*(star a*x) + star v*(star b*x) := by
    have ht := congrArg star he
    simp only [star_add,star_mul,star_one] at ht
    calc
      x = 1*x := (one_mul x).symm
      _ = _ := by rw [← ht];ring
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_right (common hm ha h₁) _)
    (dvd_mul_of_dvd_right (common hm hb h₂) _)

def Forbidden (q : ℕ) := q%5 = 2 ∨ q%5 = 3

lemma excluded (M : Measure R) (a : R) {q : ℕ} (hq : Forbidden q) : M.N a ≠ q := by
  rintro rfl
  exact hq.elim (M.square a).1 (M.square a).2

lemma single (M : Measure R) {p q k : ℕ} (hp : p.Prime)
    (hq : q=1 ∨ q.Prime ∧ Forbidden q) {a : R} (hd : M.N a ∣ p^k*q)
    (hu : ¬ IsUnit a) : p ∣ M.N a := by
  by_contra hn
  have hc := (hp.coprime_iff_not_dvd.mpr hn).symm.pow_right k
  have he := hc.dvd_of_dvd_mul_left hd
  apply hu
  apply (M.unit a).mpr
  rcases hq with rfl|⟨h,hq⟩
  · exact Nat.eq_one_of_dvd_one he
  exact (h.eq_one_or_self_of_dvd _ he).resolve_right (excluded M a hq)

theorem primary [StarRing R] {M : Measure R} (hm : Conjugate M) {x : R}
    (hx : Clean x) (hu : M.N x ≠ 1) {p q k : ℕ} (hp : p.Prime)
    (hq : q=1 ∨ q.Prime ∧ Forbidden q) (he : M.N x ∣ p^k*q) : Linked x := by
  refine ⟨mt (M.unit x).mp hu,?_⟩
  intro a b ha hb hc
  by_contra! hn
  have h₁ := single M hp hq ((norm_dvd M ha).trans he) hn.1
  have h₂ := single M hp hq ((norm_dvd M hb).trans he) hn.2
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes (apart hm hx ha hb hc) h₁ h₂)

lemma forbidden_odd {q l : ℕ} (hq : Forbidden q) (hl : Odd l) : Forbidden (q^l) := by
  obtain ⟨n,rfl⟩ := hl
  induction n with
  | zero => simpa using hq
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+2 by omega,pow_add,pow_two]
    unfold Forbidden at *
    rw [Nat.mul_mod,Nat.mul_mod q]
    rcases ih with h|h <;> rcases hq with hh|hh <;> rw [h,hh] <;> decide

lemma split_pow {p k a b : ℕ} (hp : p.Prime) (hc : Nat.Coprime a b)
    (he : p^k ∣ a*b) : p^k ∣ a ∨ p^k ∣ b := by
  by_cases hd : p ∣ a
  · exact .inl (((hc.of_dvd_left hd).pow_left k).dvd_of_dvd_mul_right he)
  exact .inr (((hp.coprime_iff_not_dvd.mpr hd).pow_left k).dvd_of_dvd_mul_left he)

lemma paired {p q k l a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hc : Nat.Coprime a b) (he : p^k*q^l = a*b) (ha : a ≠ p^k) (hb : b ≠ p^k) :
    a=1 ∨ b=1 := by
  have half : ∀ u v : ℕ, Nat.Coprime u v → p^k*q^l = u*v → u ≠ p^k → p^k ∣ u → v = 1 := by
    intro u v huv huv' hn hd
    have hv := huv.of_dvd_left hd
    have hdv : v ∣ q^l := hv.symm.dvd_of_dvd_mul_left (huv' ▸ dvd_mul_left _ _)
    have ht : q^l ∣ u*v := huv' ▸ dvd_mul_left _ _
    rcases split_pow hq huv ht with hx|hx
    · exact Nat.eq_one_of_dvd_coprimes huv (hdv.trans hx) dvd_rfl
    replace hx := Nat.dvd_antisymm hdv hx
    rw [hx] at huv'
    exact (hn (Nat.eq_of_mul_eq_mul_right (pow_pos hq.pos l) huv'.symm)).elim
  rcases split_pow hp hc (show p^k ∣ a*b from he ▸ dvd_mul_right _ _) with h|h
  · exact .inr (half _ _ hc he ha h)
  exact .inl (half _ _ hc.symm (he.trans (mul_comm ..)) hb h)

theorem odd_pair [StarRing R] {M : Measure R} (hm : Conjugate M) {x : R}
    (hx : Clean x) {p q k l : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hf : Forbidden p) (hk : Odd k) (he : M.N x = p^k*q^l) : AtomicBlock x := by
  have hd := forbidden_odd hf hk
  constructor
  · intro hu
    have h1 := (M.unit x).mp hu
    have h2 : p^k ∣ 1 := by rw [← h1,he];exact dvd_mul_right _ _
    exact excluded M x hd (h1.trans (Nat.eq_one_of_dvd_one h2).symm)
  intro a b hab hc
  have cn := apart hm hx (show a ∣ x from ⟨b,hab⟩)
    (show b ∣ x from ⟨a,hab.trans (mul_comm ..)⟩) hc
  rw [M.unit,M.unit]
  exact paired hp hq cn (by rw [← M.prod,← hab,he]) (excluded M a hd) (excluded M b hd)

end Primitive
namespace Lattice
open Lines
variable {A B x y u a b c d : ℤ}

def InSet (x y u a b : ℤ) := ∃ s t v : ℤ, a = s*x+u*t ∧ b = s*y+u*v

lemma sub (h : InSet x y u a b) (g : InSet x y u c d) (k : ℤ) :
    InSet x y u (c-k*a) (d-k*b) := by
  obtain ⟨s,t,v,rfl,rfl⟩ := h
  obtain ⟨i,j,l,rfl,rfl⟩ := g
  exact ⟨i-k*s,j-k*t,l-k*v,by ring,by ring⟩

lemma multiple (h : InSet x y u a b) (hn : u ∣ form A B x y) : u ∣ form A B a b := by
  obtain ⟨s,t,v,rfl,rfl⟩ := h
  have he : form A B (s*x+u*t) (s*y+u*v) =
      s^2*form A B x y + u*(2*s*x*t+u*t^2+B*(s*x*v+t*s*y+u*t*v)-A*(2*s*y*v+u*v^2)) := by
    unfold form;ring
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right hn _) (dvd_mul_right ..)

lemma positive (h : B^2+4*A < 0) (hu : 0 < u) (hd : a*d-b*c=u) : 0 < form A B a b := by
  by_cases hb : b = 0
  · have ha : a ≠ 0 := fun he => by simp [hb,he] at hd;omega
    simpa [form,hb] using sq_pos_of_ne_zero ha
  unfold form
  nlinarith only [sq_nonneg (2*a+B*b),mul_neg_of_neg_of_pos h (sq_pos_of_ne_zero hb)]

lemma shortest (h : B^2+4*A < 0) (hu : 0 < u) (hg : IsCoprime x y) :
    ∃ a b, InSet x y u a b ∧ 0 < form A B a b ∧
      3*(form A B a b)^2 ≤ -(B^2+4*A)*u^2 := by
  let Q (m : ℤ) := ∃ a b c d, InSet x y u a b ∧ InSet x y u c d ∧
    a*d-b*c=u ∧ form A B a b=m
  obtain ⟨i,j,he⟩ := hg
  have st : Q (form A B x y) := by
    refine ⟨x,y,-u*j,u*i,⟨1,0,0,by ring,by ring⟩,⟨0,-j,i,by ring,by ring⟩,?_,rfl⟩
    linear_combination u*he
  have low : ∃ n, ∀ m, Q m → n ≤ m := by
    refine ⟨0,?_⟩
    rintro _ ⟨a,b,c,d,_,_,hd,rfl⟩
    exact (positive h hu hd).le
  obtain ⟨_,⟨a,b,c,d,ha,hc,hd,rfl⟩,hl⟩ := Int.exists_least_of_bdd low ⟨_,st⟩
  have hp := positive h hu hd
  refine ⟨a,b,ha,hp,?_⟩
  let L := 2*a*c+B*(a*d+b*c)-2*A*b*d
  obtain ⟨v,⟨k,hk⟩,hl₁,hl₂⟩ := Plane.center 0 L hp
  have hmin := hl (form A B (c-(-k)*a) (d-(-k)*b))
    ⟨_,_,-a,-b,sub ha hc (-k),by simpa using sub ha (show InSet x y u 0 0 from ⟨0,0,0,by ring,by ring⟩) 1,by linear_combination hd,rfl⟩
  have ht := mul_le_mul_of_nonneg_left hmin hp.le
  have heq : 4*(form A B a b*form A B (c-(-k)*a) (d-(-k)*b)) =
      (2*v+L)^2 - (B^2+4*A)*u^2 := by
    rw [show v=form A B a b*k by omega,← hd]
    unfold form L
    ring
  nlinarith only [ht,heq,mul_nonneg (sub_nonneg.mpr hl₁) (sub_nonneg.mpr hl₂)]

def allowed (w n : ℤ) := n%5=1 ∨ n%5=4 ∨ n%25=w ∨ n%25=25-w
instance (w n : ℤ) : Decidable (allowed w n) := by unfold allowed;infer_instance

def Table (A B w : ℤ) :=
  ∀ i j : Fin 25, allowed w (form A B i.val j.val) ∨ i.val%5=0 ∧ j.val%5=0

lemma test5 : Table (-5) 0 5 := by unfold Table; decide +kernel
lemma test35 : Table (-9) 1 10 := by unfold Table; decide +kernel

lemma check_table {w : ℤ} (tt : Table A B w) (i j : ℤ) :
    allowed w (form A B i j) ∨ (5:ℤ) ∣ i ∧ (5:ℤ) ∣ j := by
  let r : Fin 25 := ⟨(i%25).toNat,by omega⟩
  let s : Fin 25 := ⟨(j%25).toNat,by omega⟩
  have hi : (r.val:ℤ) ≡ i [ZMOD 25] := by change (↑(i%25).toNat:ℤ)%25 = _;omega
  have hj : (s.val:ℤ) ≡ j [ZMOD 25] := by change (↑(j%25).toNat:ℤ)%25 = _;omega
  have he : form A B r.val s.val ≡ form A B i j [ZMOD 25] :=
    ((hi.pow 2).add ((hi.mul_left B).mul hj)).sub ((hj.pow 2).mul_left A)
  rcases tt r s with h|h
  · left
    unfold allowed at *
    have he5 := he.of_dvd (show (5:ℤ) ∣ 25 by decide)
    unfold Int.ModEq at he he5
    omega
  right
  exact ⟨(hi.of_dvd (by decide : (5:ℤ) ∣ 25)).dvd_iff.mp (by omega),
    (hj.of_dvd (by decide : (5:ℤ) ∣ 25)).dvd_iff.mp (by omega)⟩

lemma compatible {w k : ℤ} (hw : w=5 ∨ w=10) (hs : allowed w u)
    (hm : allowed w (u*k) ∨ (25:ℤ) ∣ u*k) (hl : 0 < k) (hr : k ≤ 3) : k=1 := by
  unfold allowed at *
  interval_cases k <;> omega

lemma small {w : ℤ} (tt : Table A B w) (hw : w=5 ∨ w=10) (h : -35 ≤ B^2+4*A) (hd : B^2+4*A < 0) (hu : 0 < u)
    (hg : IsCoprime x y) (hn : u ∣ form A B x y) (hs : allowed w u) :
    ∃ a b, InSet x y u a b ∧ form A B a b = u := by
  obtain ⟨a,b,ha,hp,hb⟩ := shortest hd hu hg
  obtain ⟨k,hk⟩ := multiple ha hn
  have hl : 0 < k := pos_of_mul_pos_right (hk ▸ hp : 0 < u*k) hu.le
  have hr : k ≤ 3 := by
    rw [hk,mul_pow] at hb
    have ht := le_of_mul_le_mul_right (show 3*k^2*u^2 ≤ -(B^2+4*A)*u^2 by
      linarith) (sq_pos_of_pos hu)
    nlinarith
  have hm : allowed w (form A B a b) ∨ (25:ℤ) ∣ form A B a b := by
    rcases check_table tt a b with h1|⟨⟨i,hi⟩,⟨j,hj⟩⟩
    · exact .inl h1
    right
    rw [hi,hj]
    exact ⟨form A B i j,by unfold form;ring⟩
  refine ⟨a,b,ha,?_⟩
  have : k = 1 := compatible hw hs (hk ▸ hm) hl hr
  rw [hk,this,mul_one]

lemma decompose (h : InSet x y u a b) (hn : u ∣ form A B x y)
    (hu : 0 < u) (ha : form A B a b=u) :
    ∃ c d : ℤ, x = a*c+A*b*d ∧ y = a*d+b*c+B*b*d := by
  have h1 : u ∣ x*(a+B*b)-A*y*b := by
    obtain ⟨s,t,v,rfl,rfl⟩ := h
    rw [show x*(s*x+u*t+B*(s*y+u*v))-A*y*(s*y+u*v) =
      s*form A B x y+u*(x*t+B*x*v-A*y*v) by unfold form;ring]
    exact dvd_add (dvd_mul_of_dvd_right hn _) (dvd_mul_right ..)
  have h2 : u ∣ a*y-b*x := by
    obtain ⟨s,t,v,rfl,rfl⟩ := h
    exact ⟨t*y-v*x,by ring⟩
  obtain ⟨c,hc⟩ := h1
  obtain ⟨d,hd⟩ := h2
  unfold form at ha
  refine ⟨c,d,mul_left_cancel₀ hu.ne' ?_,mul_left_cancel₀ hu.ne' ?_⟩
  · linear_combination a*hc + A*b*hd - x*ha
  linear_combination b*hc + (a+B*b)*hd - y*ha

open Primitive

structure Data (M : Measure R) (w : ℤ) (z : R) : Prop where
  clean : Clean z
  valid : ∀ v : R, v ∣ z → allowed w (M.N v)
  get : ∀ m : ℕ, 0 < m → m ∣ M.N z → allowed w m → ∃ v : R, v ∣ z ∧ M.N v = m

lemma clean5 (z : D5) : Clean z ↔ IsCoprime z.re z.im := by
  rw [Int.isCoprime_iff_nat_coprime]
  constructor
  · intro h
    by_contra hn
    obtain ⟨p,hp,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    obtain ⟨i,hi⟩ := Int.natCast_dvd.mpr h1
    obtain ⟨j,hj⟩ := Int.natCast_dvd.mpr h2
    exact h p hp ⟨⟨i,j⟩,by apply Zsqrtd.ext <;> simp [hi,hj]⟩
  rintro h p hp ⟨t,ht⟩
  apply hp.ne_one
  apply Nat.eq_one_of_dvd_coprimes h <;> rw [← Int.natCast_dvd,ht] <;> simp

lemma value5 (z : D5) : (measure5.N z : ℤ) = form (-5) 0 z.re z.im := by
  change ((Zsqrtd.norm z).natAbs:ℤ) = _
  have hn := Zsqrtd.norm_nonneg (by decide) z
  rw [show ((Zsqrtd.norm z).natAbs:ℤ) = Zsqrtd.norm z by omega,Zsqrtd.norm_def,form]
  ring

lemma data5 {z : D5} (hz : IsCoprime z.re z.im) : Data measure5 5 z := by
  have ht := test5
  refine ⟨(clean5 z).mpr hz,?_,?_⟩
  · intro v hv
    have hc := (clean5 v).mp (fun p hp hd => (clean5 z).mpr hz p hp (hd.trans hv))
    rw [value5]
    rcases check_table ht v.re v.im with h|⟨h₁,h₂⟩
    · exact h
    have := Int.isUnit_iff.mp (hc.isUnit_of_dvd' h₁ h₂)
    omega
  intro m hm hd hs
  have hd' := Int.natCast_dvd_natCast.mpr hd
  rw [value5] at hd'
  obtain ⟨a,b,ha,he⟩ := small ht (by decide) (by decide) (by decide) (by omega) hz hd' hs
  obtain ⟨c,d,h1,h2⟩ := decompose ha hd' (by omega) he
  refine ⟨⟨a,b⟩,⟨⟨c,d⟩,?_⟩,?_⟩
  · apply Zsqrtd.ext
    · exact h1
    simpa using h2
  exact Int.ofNat_inj.mp ((value5 _).trans he)

lemma clean35 (z : D35) : Clean z ↔ IsCoprime z.re z.im := by
  rw [Int.isCoprime_iff_nat_coprime]
  constructor
  · intro h
    by_contra hn
    obtain ⟨p,hp,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    obtain ⟨i,hi⟩ := Int.natCast_dvd.mpr h1
    obtain ⟨j,hj⟩ := Int.natCast_dvd.mpr h2
    exact h p hp ⟨⟨i,j⟩,by apply QuadraticAlgebra.ext <;> simp [hi,hj]⟩
  rintro h p hp ⟨t,ht⟩
  apply hp.ne_one
  apply Nat.eq_one_of_dvd_coprimes h <;> rw [← Int.natCast_dvd,ht] <;> simp

lemma value35 (z : D35) : (measure35.N z : ℤ) = form (-9) 1 z.re z.im := by
  change ((QuadraticAlgebra.norm z).natAbs:ℤ) = _
  have hn := pos35 z
  rw [show ((QuadraticAlgebra.norm z).natAbs:ℤ) = QuadraticAlgebra.norm z by omega,QuadraticAlgebra.norm_def,form]
  ring

lemma data35 {z : D35} (hz : IsCoprime z.re z.im) : Data measure35 10 z := by
  have ht := test35
  refine ⟨(clean35 z).mpr hz,?_,?_⟩
  · intro v hv
    have hc := (clean35 v).mp (fun p hp hd => (clean35 z).mpr hz p hp (hd.trans hv))
    rw [value35]
    rcases check_table ht v.re v.im with h|⟨h₁,h₂⟩
    · exact h
    have := Int.isUnit_iff.mp (hc.isUnit_of_dvd' h₁ h₂)
    omega
  intro m hm hd hs
  have hd' := Int.natCast_dvd_natCast.mpr hd
  rw [value35] at hd'
  obtain ⟨a,b,ha,he⟩ := small ht (by decide) (by decide) (by decide) (by omega) hz hd' hs
  obtain ⟨c,d,h1,h2⟩ := decompose ha hd' (by omega) he
  refine ⟨⟨a,b⟩,⟨⟨c,d⟩,?_⟩,?_⟩
  · apply QuadraticAlgebra.ext
    · exact h1
    simpa using h2
  exact Int.ofNat_inj.mp ((value35 _).trans he)

variable {M : Measure R} {w : ℤ} {z : R}

lemma from_norm [StarRing R] (hm : Conjugate M) {a b : R}
    (hc : (M.N a).Coprime (M.N b)) : IsCoprime a b := by
  have h := hc.isCoprime.map (Int.castRingHom R)
  simp only [Int.coe_castRingHom,Int.cast_natCast,hm _] at h
  exact h.of_mul_left_left.of_mul_right_left

def Single (w : ℤ) (n : ℕ) := n ≠ 1 ∧ ∀ i j : ℕ, i*j=n →
  allowed w i → i.Coprime j → i=1 ∨ j=1

def Tight (w : ℤ) (n : ℕ) := n ≠ 1 ∧ ∀ i j : ℕ, i ∣ n → j ∣ n →
  allowed w i → allowed w j → i.Coprime j → i=1 ∨ j=1

lemma Data.pos (h : Data M w z) (hw : w=5 ∨ w=10) : 0 < M.N z := by
  have ha := h.valid z dvd_rfl
  unfold allowed at ha
  omega

theorem block_iff [StarRing R] (hm : Conjugate M) (hw : w=5 ∨ w=10)
    (h : Data M w z) : AtomicBlock z ↔ Single w (M.N z) := by
  constructor
  · intro hc
    refine ⟨mt (M.unit z).mpr hc.1,?_⟩
    intro i j he hi hp
    have hn := h.pos hw
    rw [← he] at hn
    have hip := Nat.pos_of_mul_pos_right hn
    obtain ⟨a,⟨b,hab⟩,ha⟩ := h.get i hip ⟨j,he.symm⟩ hi
    have hb : M.N b = j := by
      apply Nat.mul_left_cancel hip
      rw [he,hab,M.prod,ha]
    have hh := hc.2 _ _ hab (from_norm hm (by rw [ha,hb];exact hp))
    rwa [M.unit,M.unit,ha,hb] at hh
  rintro ⟨hn,hc⟩
  refine ⟨mt (M.unit z).mp hn,?_⟩
  intro a b he hp
  have ha : a ∣ z := ⟨b,he⟩
  have hb : b ∣ z := ⟨a,he.trans (mul_comm ..)⟩
  rw [M.unit,M.unit]
  exact hc _ _ (by rw [← M.prod,← he]) (h.valid _ ha) (apart hm h.clean ha hb hp)

theorem linked_iff [StarRing R] (hm : Conjugate M) (hw : w=5 ∨ w=10)
    (h : Data M w z) : Linked z ↔ Tight w (M.N z) := by
  constructor
  · intro hc
    refine ⟨mt (M.unit z).mpr hc.1,?_⟩
    intro i j hi hj h₁ h₂ hp
    obtain ⟨a,had,ha⟩ := h.get i (Nat.pos_of_dvd_of_pos hi (h.pos hw)) hi h₁
    obtain ⟨b,hbd,hb⟩ := h.get j (Nat.pos_of_dvd_of_pos hj (h.pos hw)) hj h₂
    have hh := hc.2 a b had hbd (from_norm hm (by rw [ha,hb];exact hp))
    rwa [M.unit,M.unit,ha,hb] at hh
  rintro ⟨hn,hc⟩
  refine ⟨mt (M.unit z).mp hn,?_⟩
  intro a b ha hb hp
  rw [M.unit,M.unit]
  exact hc _ _ (norm_dvd M ha) (norm_dvd M hb) (h.valid _ ha) (h.valid _ hb)
    (apart hm h.clean ha hb hp)

theorem primitive5 {z : D5} (hz : IsCoprime z.re z.im) :
    (AtomicBlock z ↔ Single 5 (measure5.N z)) ∧ (Linked z ↔ Tight 5 (measure5.N z)) :=
  ⟨block_iff conj5 (by decide) (data5 hz),linked_iff conj5 (by decide) (data5 hz)⟩

theorem power5 {z : D5} (hz : IsCoprime z.re z.im) {p q k : ℕ} (hp : p.Prime)
    (hq : q=1 ∨ q.Prime ∧ Forbidden q) (h₁ : measure5.N z ≠ 1)
    (he : measure5.N z ∣ p^k*q) (f : PowerSeries D5) (hf : constantCoeff f = z) : SeriesSum f := by
  have h := data5 hz
  have h0 : z ≠ 0 := by
    intro he
    have ht := h.pos (by decide)
    rw [he,measure5.zero] at ht
    omega
  exact (fiber5 h0).mpr (.inr (primary conj5 h.clean h₁ hp hq he)) f hf

theorem primitive35 {z : D35} (hz : IsCoprime z.re z.im) :
    (AtomicBlock z ↔ Single 10 (measure35.N z)) ∧ (Linked z ↔ Tight 10 (measure35.N z)) :=
  ⟨block_iff conj35 (by decide) (data35 hz),linked_iff conj35 (by decide) (data35 hz)⟩

theorem power35 {z : D35} (hz : IsCoprime z.re z.im) {p q k : ℕ} (hp : p.Prime)
    (hq : q=1 ∨ q.Prime ∧ Forbidden q) (h₁ : measure35.N z ≠ 1)
    (he : measure35.N z ∣ p^k*q) (f : PowerSeries D35) (hf : constantCoeff f = z) : SeriesSum f := by
  have h := data35 hz
  have h0 : z ≠ 0 := by
    intro he
    have ht := h.pos (by decide)
    rw [he,measure35.zero] at ht
    omega
  exact (fiber35 h0).mpr (.inr (primary conj35 h.clean h₁ hp hq he)) f hf

def divs (n : ℕ) : List ℕ :=
  (List.range (n.sqrt+1)).flatMap fun d => if d ∣ n then [d,n/d] else []

lemma divs_ok {m n : ℕ} (hn : 0 < n) : m ∈ divs n ↔ m ∣ n := by
  rw [divs,List.mem_flatMap]
  constructor
  · rintro ⟨i,_,hi⟩
    split at hi
    next h =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl
      · exact h
      exact Nat.div_dvd_of_dvd h
    simp at hi
  rintro ⟨j,hj⟩
  rcases le_total m j with h|h
  · have hm := Nat.le_sqrt.mpr (show m*m ≤ n by rw [hj];gcongr)
    exact ⟨m,List.mem_range.mpr (by omega),by rw [ite_eq_left (show m ∣ n from ⟨j,hj⟩)]; simp⟩
  have hm := Nat.le_sqrt.mpr (show j*j ≤ n by rw [hj];gcongr)
  have hp : 0 < j := Nat.pos_of_mul_pos_left (hj ▸ hn : 0 < m*j)
  refine ⟨j,List.mem_range.mpr (by omega),?_⟩
  rw [ite_eq_left (show j ∣ n from ⟨m,hj.trans (mul_comm ..)⟩),Nat.div_eq_of_eq_mul_left hp hj]
  simp

def oneTest (w : ℤ) (n : ℕ) : Bool := decide (n ≠ 1 ∧ ∀ i ∈ divs n,
    allowed w i → i.Coprime (n/i) → i=1 ∨ n/i=1)

def twoTest (w : ℤ) (n : ℕ) : Bool := decide (n ≠ 1 ∧ ∀ i ∈ divs n, ∀ j ∈ divs n,
    allowed w i → allowed w j → i.Coprime j → i=1 ∨ j=1)

lemma one_ok {n : ℕ} (hn : 0 < n) : oneTest w n = true ↔ Single w n := by
  rw [oneTest,decide_eq_true_eq,Single]
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro h i j he
    have hi : 0 < i := Nat.pos_of_mul_pos_right (he.symm ▸ hn : 0 < i*j)
    have ht := h i ((divs_ok hn).mpr ⟨j,he.symm⟩)
    rwa [Nat.div_eq_of_eq_mul_right hi he.symm] at ht
  intro h i hi
  exact h i _ (Nat.mul_div_cancel' ((divs_ok hn).mp hi))

lemma two_ok {n : ℕ} (hn : 0 < n) : twoTest w n = true ↔ Tight w n := by
  simp only [twoTest,decide_eq_true_eq,Tight,divs_ok hn]
  exact and_congr Iff.rfl ⟨fun h i j hi hj => h i hi j hj,fun h i hi j hj => h i j hi hj⟩

theorem tests5 {z : D5} (hz : IsCoprime z.re z.im) :
    (AtomicBlock z ↔ oneTest 5 (measure5.N z) = true) ∧
    (Linked z ↔ twoTest 5 (measure5.N z) = true) := by
  have hp := (data5 hz).pos (by decide)
  exact ⟨(primitive5 hz).1.trans (one_ok hp).symm,(primitive5 hz).2.trans (two_ok hp).symm⟩

theorem separate5 : AtomicBlock (⟨4,43⟩ : D5) ∧ ¬Linked (⟨4,43⟩ : D5) := by
  have ht := tests5 (z:=⟨4,43⟩) (by rw [Int.isCoprime_iff_gcd_eq_one];decide)
  rw [ht.1,ht.2]
  decide +kernel

theorem tests35 {z : D35} (hz : IsCoprime z.re z.im) :
    (AtomicBlock z ↔ oneTest 10 (measure35.N z) = true) ∧
    (Linked z ↔ twoTest 10 (measure35.N z) = true) := by
  have hp := (data35 hz).pos (by decide)
  exact ⟨(primitive35 hz).1.trans (one_ok hp).symm,(primitive35 hz).2.trans (two_ok hp).symm⟩

theorem separate35 : AtomicBlock (⟨-19,82⟩ : D35) ∧ ¬Linked (⟨-19,82⟩ : D35) := by
  have ht := tests35 (z:=⟨-19,82⟩) (by rw [Int.isCoprime_iff_gcd_eq_one];decide)
  rw [ht.1,ht.2]
  decide +kernel

end Lattice

set_option maxRecDepth 8192 in
theorem witness5 (f : PowerSeries D5) (hf : constantCoeff f = (⟨-402,7007⟩:D5)) :
    SeriesSum f := by
  apply of_base5
  rw [hf,show (⟨-402,7007⟩:D5) = ⟨-1239,-5⟩ + (⟨837,7012⟩:D5) by decide]
  apply measure5.pair
  · change Pass (2*767623)
    right
    rw [(Nat.minFac_eq_two_iff _).mpr (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact ⟨.inl rfl,by norm_num⟩
  left
  change Nat.Prime 246541289
  norm_num

set_option maxRecDepth 8192 in
theorem witness35 (f : PowerSeries D35) (hf : constantCoeff f = (⟨767,7679⟩:D35)) :
    SeriesSum f := by
  apply of_base35
  rw [hf,show (⟨767,7679⟩:D35) = ⟨1777,-2⟩ + (⟨-1010,7681⟩:D35) by decide]
  apply measure35.pair
  · left
    change Nat.Prime 3154211
    norm_num
  left
  change Nat.Prime 524242139
  norm_num

namespace NoList

lemma nonunit [CharZero R] (hs : OnlySigns R) {p : ℕ} (hp : p.Prime) :
    ¬ IsUnit (p:R) := by
  intro h
  have hn := hp.one_lt
  rcases hs _ h with he|he
  · have he' : p=1 := by exact_mod_cast he
    omega
  have he' : (p:R)+1=0 := by rw [he];ring
  have ht : p+1=0 := by exact_mod_cast he'
  omega

theorem escape [CharZero R] (hs : OnlySigns R) (S : Finset R) :
    ∃ z : R, ∀ a ∈ S, ¬ AtomicBlock (z-a) := by
  classical
  let E := Fintype.equivFin (↥S × Bool)
  let p (i : ↥S × Bool) := Nat.nth Nat.Prime (E i).val
  let P (i : ↥S × Bool) : R := p i
  have hp (i) : (p i).Prime := Nat.prime_nth_prime _
  have hc (i j : ↥S × Bool) (hne : i ≠ j) : IsCoprime (P i) (P j) := by
    have hd : p i ≠ p j := fun h => hne (E.injective (Fin.ext
      ((Nat.nth_strictMono (p:=Nat.Prime) Nat.infinite_setOfPred_prime).injective h)))
    have h := ((Nat.coprime_primes (hp i) (hp j)).mpr hd).isCoprime.map (Int.castRingHom R)
    simpa [P] using h
  let I (i : ↥S × Bool) := Ideal.span {P i ^ 2}
  have hi : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hn
    exact (Ideal.isCoprime_span_singleton_iff _ _).mpr (hc _ _ hn).pow
  obtain ⟨z,hz⟩ := Ideal.exists_forall_sub_mem_ideal hi
    (fun i => if i.2 then i.1.val else i.1.val + P i)
  refine ⟨z,?_⟩
  intro a ha hb
  let i : ↥S × Bool := (⟨a,ha⟩,false)
  let j : ↥S × Bool := (⟨a,ha⟩,true)
  have hc' : IsCoprime (P j) (P i) := hc j i (by simp [i,j])
  obtain ⟨t,ht⟩ : P i ^ 2 ∣ z - (a+P i) := Ideal.mem_span_singleton.mp (hz i)
  have ht' : z-a = P i*(1+P i*t) := by linear_combination ht
  have hj : P j ^ 2 ∣ z-a := Ideal.mem_span_singleton.mp (hz j)
  rw [ht'] at hj
  have hm := hc'.dvd_of_dvd_mul_left ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hj)
  have hu := (hb.2 _ _ ht' (isCoprime_one_right.add_mul_left_right t)).resolve_left
    (nonunit hs (hp i))
  exact nonunit hs (hp j) (isUnit_of_dvd_unit hm hu)

theorem miss5 (S : Finset D5) : ∃ z : D5, ∀ a ∈ S, ¬ AtomicBlock (z-a) := escape signs5 S
theorem miss35 (S : Finset D35) : ∃ z : D35, ∀ a ∈ S, ¬ AtomicBlock (z-a) := escape signs35 S

end NoList

def Avoid (S : Finset R) (z : R) := ∀ g h : PowerSeries R,
  Irreducible g → Irreducible h → constantCoeff (g+h) = z → constantCoeff g ∉ S

lemma infinitely [CharZero R] (hs : OnlySigns R) {u : R} (hu : AtomicBlock u) (S : Finset R) :
    Set.Infinite {z : R | Avoid S z} := by
  classical
  intro hf
  obtain ⟨z,hz⟩ := NoList.escape hs (S ∪ hf.toFinset.image (fun t => t-u))
  have h : Avoid S z := by
    intro g h _ hh he hm
    apply hz (constantCoeff g) (Finset.mem_union_left _ hm)
    rw [← he,map_add,add_sub_cancel_left]
    exact block_needed hh
  have hm := hf.mem_toFinset.mpr (show z ∈ {t : R | Avoid S t} from h)
  apply hz (z-u) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm))
  rw [sub_sub_cancel]
  exact hu

theorem infinitely5 (S : Finset D5) : Set.Infinite {z : D5 | Avoid S z} :=
  infinitely signs5 (measure5.atom (x:=2) (show Pass 4 from by decide)).2 S

theorem infinitely35 (S : Finset D35) : Set.Infinite {z : D35 | Avoid S z} :=
  infinitely signs35 (measure35.atom (x:=2) (show Pass 4 from by decide)).2 S

#print axioms SeriesLift.Double.Node.factor
#print axioms SeriesLift.Double.Node.obstruct
#print axioms SeriesLift.Double.scalar_necessary
#print axioms SeriesLift.Double.scalar_sufficient
#print axioms SeriesLift.Double.Plane.all5
#print axioms SeriesLift.Double.Plane.all35
#print axioms SeriesLift.Double.squares5
#print axioms SeriesLift.Double.base5_iff
#print axioms SeriesLift.Double.base35_iff
#print axioms SeriesLift.Double.linked_iff
#print axioms SeriesLift.Double.fiber5
#print axioms SeriesLift.Double.fiber35
#print axioms SeriesLift.Double.arithmetic5
#print axioms SeriesLift.Double.arithmetic35
#print axioms SeriesLift.Double.Lines.local5
#print axioms SeriesLift.Double.Lines.local35
#print axioms SeriesLift.Double.Lines.pair_from_primes
#print axioms SeriesLift.Double.Lines.via_pair5
#print axioms SeriesLift.Double.Lines.via_pair35
#print axioms SeriesLift.Double.Primitive.primary
#print axioms SeriesLift.Double.Primitive.odd_pair
#print axioms SeriesLift.Double.Lattice.small
#print axioms SeriesLift.Double.Lattice.primitive5
#print axioms SeriesLift.Double.Lattice.primitive35
#print axioms SeriesLift.Double.Lattice.power5
#print axioms SeriesLift.Double.Lattice.power35
#print axioms SeriesLift.Double.Lattice.tests5
#print axioms SeriesLift.Double.Lattice.tests35
#print axioms SeriesLift.Double.Lattice.separate5
#print axioms SeriesLift.Double.Lattice.separate35
#print axioms SeriesLift.Double.witness5
#print axioms SeriesLift.Double.witness35
#print axioms SeriesLift.Double.NoList.miss5
#print axioms SeriesLift.Double.NoList.miss35
#print axioms SeriesLift.Double.infinitely5
#print axioms SeriesLift.Double.infinitely35

end Double
end SeriesLift
end
