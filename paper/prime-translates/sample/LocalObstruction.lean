import BankBarrier
import CriticalMoment
import BankFamilies

open Finset Real Filter
noncomputable section
namespace PrimePairSieve.PrimeBank
open Critical Banks

def column (X d a p : ℕ) :=
  (Ioc (2*X) (3*X)).filter (fun n => n ≡ a [MOD d] ∧ (n-p).Prime)

def slice (X d a : ℕ) := (Ioc (2*X) (3*X)).filter fun n => n ≡ a [MOD d]

lemma uniform_pnt {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ i ∈ units d, ∀ y : ℕ, X ≤ y → y ≤ 3*X →
      (d.totient:ℝ)⁻¹ * y - 4*δ*X ≤ ((classPrimes d i y).card:ℝ)*log X ∧
      ((classPrimes d i y).card:ℝ)*log X ≤ (d.totient:ℝ)⁻¹ * y + 3*δ*X := by
  rw [eventually_all_finset]
  intro i hi
  have t := class_limit hd (mem_filter.mp hi).2
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((t.eventually_const_lt
    (show (d.totient:ℝ)⁻¹ - δ < (d.totient:ℝ)⁻¹ by linarith)).and
    (t.eventually_lt_const (show (d.totient:ℝ)⁻¹ < (d.totient:ℝ)⁻¹ + δ by linarith)))
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 2,count_large,
    logX.eventually (eventually_ge_atTop (6*log 3/δ))] with X hx hx' hc hl y hy hy'
  have xp : (1:ℝ) < X := by exact_mod_cast hx'
  have yl : (X:ℝ) ≤ y := by exact_mod_cast hy
  have yu : (y:ℝ) ≤ 3*X := by exact_mod_cast hy'
  have yp : (0:ℝ) < y := by linarith
  have lp := log_pos xp
  obtain ⟨a,b⟩ := hn y (hx.trans hy)
  have l := (lt_div_iff₀ yp).mp a
  have u := (div_lt_iff₀ yp).mp b
  have dif := log_le_log yp yu
  rw [log_mul (by norm_num) (by linarith)] at dif
  have sub : classPrimes d i y ⊆ (3*X).primesLE := by
    intro q h
    obtain ⟨he,hp,_⟩ := mem_filter.mp h
    exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp he).2.trans hy',hp⟩
  have hC : ((classPrimes d i y).card:ℝ) * log 3 ≤ δ * X := by
    have cap : ((classPrimes d i y).card:ℝ) * log X ≤ 6 * X :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) lp.le).trans hc
    apply le_of_mul_le_mul_right _ lp
    linarith [mul_le_mul_of_nonneg_right cap (log_nonneg (by norm_num : (1:ℝ) ≤ 3)),
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hl) (Nat.cast_nonneg X)]
  constructor
  · linarith [mul_le_mul_of_nonneg_left yu hδ.le,
      mul_le_mul_of_nonneg_left dif (Nat.cast_nonneg (α:=ℝ) (classPrimes d i y).card)]
  linarith [mul_le_mul_of_nonneg_left yu hδ.le,
    mul_le_mul_of_nonneg_left (log_le_log (by linarith) yl)
      (Nat.cast_nonneg (α:=ℝ) (classPrimes d i y).card)]

theorem column_bound {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ a p : ℕ, p ≤ X →
      ((column X d a p).card:ℝ) * log X ≤ ((d.totient:ℝ)⁻¹+δ)*X := by
  filter_upwards [uniform_pnt hd (show 0 < δ/7 by positivity),eventually_ge_atTop d]
    with X hX hx a p hp
  have tp : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  rcases eq_empty_or_nonempty (column X d a p) with h|⟨v,hv⟩
  · rw [h,card_empty,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨hi,he,pr⟩ := mem_filter.mp hv
  obtain ⟨lo,up⟩ := mem_Ioc.mp hi
  let i := (v-p)%d
  have cop : i.Coprime d := by
    have hh : d.Coprime (v-p) := (pr.coprime_iff_not_dvd.mpr
      fun dv => by have := Nat.le_of_dvd hd dv; omega).symm
    unfold i Nat.Coprime
    rw [← Nat.gcd_rec]
    exact hh
  have ht : i ∈ units d := mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),cop⟩
  let U := classPrimes d i (3*X-p)
  let L := classPrimes d i (2*X-p)
  have sub : L ⊆ U := filter_subset_filter _ (Ioc_subset_Ioc (by omega) (by omega))
  have size : (column X d a p).card ≤ (U \ L).card := by
    apply card_le_card_of_injOn (fun n => n-p)
    · intro n hn
      obtain ⟨hw,hr,hq⟩ := mem_filter.mp hn
      obtain ⟨l,u⟩ := mem_Ioc.mp hw
      have eq : n-p ≡ v-p [MOD d] :=
        Nat.ModEq.add_left_cancel (Nat.ModEq.refl p) (by
          rw [Nat.add_sub_of_le (by omega : p ≤ n),Nat.add_sub_of_le (by omega : p ≤ v)]
          exact hr.trans he.symm)
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp;omega,by dsimp;omega⟩,
        hq,eq.trans (Nat.mod_modEq _ _).symm⟩,
        fun h => by have t := (mem_Ioc.mp (mem_filter.mp h).1).2;dsimp at t;omega⟩
    intro n hn m hm e
    have := (mem_Ioc.mp (mem_filter.mp hn).1).1
    have := (mem_Ioc.mp (mem_filter.mp hm).1).1
    dsimp at e
    omega
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (log_natCast_nonneg X)).trans ?_
  rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
  have l := (hX i ht (2*X-p) (by omega) (by omega)).1
  have u := (hX i ht (3*X-p) (by omega) (by omega)).2
  have eq : ((3*X-p:ℕ):ℝ) = ((2*X-p:ℕ):ℝ) + X :=
    by exact_mod_cast (show 3*X-p = 2*X-p+X by omega)
  rw [eq] at u
  unfold L U
  linarith

lemma slice_size {X d a : ℕ} (ha : a < d) :
    (X:ℝ) / d ≤ (slice X d a).card + 1 := by
  obtain ⟨v,hl,hu,he⟩ := GoldbachBarrier.interval_hit ha (2*X)
  have h : (range (X/d)).card ≤ (slice X d a).card := by
    apply card_le_card_of_injOn (fun k => v+d*k)
    · intro k hk
      have t := (Nat.mul_le_mul_left d (Nat.succ_le_of_lt (mem_range.mp hk))).trans
        (Nat.mul_div_le X d)
      rw [Nat.mul_succ] at t
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp;omega,by dsimp;omega⟩,?_⟩
      simpa [Nat.ModEq] using he
    intro i _ j _ e
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (Nat.add_left_cancel e)
  rw [card_range] at h
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [div_le_iff₀ dp]
  exact_mod_cast ((Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp (Nat.lt_succ_of_le h)).le

open scoped Classical in
def live (d a : ℕ) (B : Finset ℕ) :=
  B.filter (fun p => ∀ r : ℕ, r.Prime → r ∣ d → ¬ p ≡ a [MOD r])

lemma usable {d a p n X : ℕ} (hd : 0 < d) (hx : d ≤ X)
    {B : Finset ℕ} (hb : ∀ p ∈ B, p ≤ X) (hp : p ∈ B)
    (hn : n ∈ slice X d a) (pr : (n-p).Prime) : p ∈ live d a B := by
  classical
  obtain ⟨hi,he⟩ := mem_filter.mp hn
  have hl := (mem_Ioc.mp hi).1
  have le := hb p hp
  refine mem_filter.mpr ⟨hp,?_⟩
  intro r hr hv hh
  have dv := (Nat.modEq_iff_dvd' (show p ≤ n by omega)).mp (hh.trans (he.of_dvd hv).symm)
  have := Nat.le_of_dvd hd hv
  exact hr.ne_one ((Nat.dvd_prime pr).mp dv |>.resolve_right (by omega))

end PrimePairSieve.PrimeBank
