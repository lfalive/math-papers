import Mathlib
open Finset Filter Real
open scoped BigOperators
noncomputable section
namespace GoldbachBarrier

def wheel (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 - (p:ℝ)⁻¹)

lemma wheel_nn {S : Finset ℕ} (h : ∀ p ∈ S, Nat.Prime p) : 0 ≤ wheel S := by
  apply prod_nonneg
  intro p hp
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (h p hp).one_lt.le))

lemma harmonic_wheel (m : ℕ) : log m * wheel m.primesLE ≤ 1 := by
  let f : ℕ →* ℝ := ⟨⟨fun k => (k:ℝ)⁻¹, by simp⟩, by simp [mul_comm]⟩
  have small {p : ℕ} (hp : Nat.Prime p) : ‖f p‖ < 1 := by
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hh := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) small (m+1)).2
  have hL : log (m:ℝ) ≤ ∏ p ∈ (m+1).primesBelow, (1 - f p)⁻¹ := by
    have h := log_le_harmonic_floor m (by positivity)
    rw [Nat.floor_natCast,harmonic_eq_sum_Icc] at h
    push_cast at h
    apply h.trans
    let g : ↥(Icc 1 m) → ↥((m+1).smoothNumbers) := fun a =>
      ⟨a.val,Nat.mem_smoothNumbers_of_lt (mem_Icc.mp a.property).1
        (Nat.lt_succ_of_le (mem_Icc.mp a.property).2)⟩
    have gi : Function.Injective g := fun _ _ e => Subtype.ext (congrArg (fun a : ↥((m+1).smoothNumbers) => a.val) e)
    have he := hh.summable.sum_le_tsum (univ.image g) (fun i _ => show 0 ≤ (i.val:ℝ)⁻¹ by positivity)
    rw [sum_image gi.injOn] at he
    rw [← sum_attach,attach_eq_univ]
    exact he.trans_eq hh.tsum_eq
  have eq : (m+1).primesBelow = m.primesLE := by
    ext i
    simp [Nat.mem_primesBelow,Nat.mem_primesLE]
  rw [eq,prod_inv_distrib] at hL
  have nn := wheel_nn (S:=m.primesLE) (fun _ hp => (Nat.mem_primesLE.mp hp).2)
  change log (m:ℝ) ≤ (wheel m.primesLE)⁻¹ at hL
  exact (mul_le_mul_of_nonneg_right hL nn).trans inv_mul_le_one

lemma eliminate (B : Finset ℕ) {q : ℕ} (hq : q.Prime) :
    ∃ r : ℕ, ((B.filter fun p => p % q ≠ r).card : ℝ) ≤
      (B.card:ℝ) * (1 - (q:ℝ)⁻¹) := by
  let f := fun p => p % q
  have count : ∑ r ∈ range q, (B.filter fun p => f p = r).card = B.card := by
    rw [sum_card_fiberwise_eq_card_filter]
    simp [f,Nat.mod_lt _ hq.pos]
  have h1 : (∑ _r ∈ range q, B.card) ≤
      ∑ r ∈ range q, q * (B.filter fun p => f p = r).card := by
    rw [← mul_sum, count,sum_const,card_range,smul_eq_mul]
  obtain ⟨r,_,hr⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hq.ne_zero) h1
  have hc := card_filter_add_card_filter_not (s:=B) (fun p => f p = r)
  refine ⟨r,?_⟩
  have hq' : (0:ℝ) < q := by exact_mod_cast hq.pos
  have he : (B.card:ℝ) ≤ q * ((B.filter fun p => f p = r).card:ℝ) := by exact_mod_cast hr
  have eq : ((B.filter fun p => f p = r).card:ℝ) + ((B.filter fun p => f p ≠ r).card:ℝ)
      = (B.card:ℝ) := by exact_mod_cast hc
  rw [mul_sub, mul_one, ← div_eq_mul_inv]
  have il := (div_le_iff₀' hq').mpr he
  change ((B.filter fun p => f p ≠ r).card:ℝ) ≤ _
  linarith

def Covered (S : Finset ℕ) (r : ℕ → ℕ) (p : ℕ) : Prop :=
  ∃ q ∈ S, p ≡ r q [MOD q]

lemma greedy (S B : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    ∃ (r : ℕ → ℕ) (E : Finset ℕ), (E.card:ℝ) ≤ B.card * wheel S ∧
      ∀ p ∈ B, p ∈ E ∨ Covered S r p := by
  induction S using Finset.induction_on generalizing B with
  | empty => exact ⟨fun _ => 0,B,by simp [wheel],fun _ h => .inl h⟩
  | @insert q S hq ih =>
    have prime := hs q (mem_insert_self q S)
    obtain ⟨a,ha⟩ := eliminate B prime
    obtain ⟨r,E,hE,hB⟩ := ih (B.filter fun p => p % q ≠ a)
      (fun p hp => hs p (mem_insert_of_mem hp))
    refine ⟨Function.update r q a,E,hE.trans ?_,?_⟩
    · have nn := wheel_nn (S:=S) (fun p hp => hs p (mem_insert_of_mem hp))
      refine (mul_le_mul_of_nonneg_right ha nn).trans_eq ?_
      simp [wheel,prod_insert hq,mul_assoc]
    intro p hp
    by_cases h : p % q = a
    · right
      refine ⟨q,mem_insert_self q S,?_⟩
      rw [Function.update_self,← h]
      exact (Nat.mod_modEq p q).symm
    rcases hB p (mem_filter.mpr ⟨hp,h⟩) with he|⟨l,hl,hp⟩
    · exact Or.inl he
    refine .inr ⟨l, mem_insert_of_mem hl,?_⟩
    rw [Function.update_of_ne (show l ≠ q from ne_of_mem_of_not_mem hl hq)]
    exact hp

lemma finish_cover (E T : Finset ℕ) (h : E.card ≤ T.card) :
    ∃ (U : Finset ℕ) (r : ℕ → ℕ), U ⊆ T ∧ U.card = E.card ∧ ∀ p ∈ E, Covered U r p := by
  induction E using Finset.induction_on generalizing T with
  | empty => exact ⟨∅,fun _ => 0,by simp⟩
  | @insert a E ha ih =>
    rw [card_insert_of_notMem ha] at h
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨U,r,hu,he,hn⟩ := ih (T.erase q) (by rw [card_erase_of_mem hq];omega)
    have nq : q ∉ U := fun hx => notMem_erase _ _ (hu hx)
    refine ⟨insert q U,Function.update r q a,insert_subset hq (hu.trans (erase_subset _ _)),?_,?_⟩
    · rw [card_insert_of_notMem nq,card_insert_of_notMem ha,he]
    intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact ⟨q,mem_insert_self _ _, by rw [Function.update_self]⟩
    obtain ⟨l,hl,hp⟩ := hn p hp
    exact ⟨l, mem_insert_of_mem hl, by rw [Function.update_of_ne (ne_of_mem_of_not_mem hl nq)]; exact hp⟩

lemma join_cover (B S T : Finset ℕ) (h : ∀ q ∈ S, Nat.Prime q) (hd : Disjoint S T)
    (ha : (B.card:ℝ) * wheel S ≤ T.card) :
    ∃ (U : Finset ℕ) (r : ℕ → ℕ), U ⊆ T ∧ (U.card:ℝ) ≤ B.card * wheel S ∧
      ∀ p ∈ B, Covered (S ∪ U) r p := by
  obtain ⟨f,E,he,hb⟩ := greedy S B h
  obtain ⟨U,g,hu,hn,hg⟩ := finish_cover E T (by exact_mod_cast he.trans ha)
  refine ⟨U,fun q => if q ∈ S then f q else g q,hu,hn ▸ he,?_⟩
  intro p hp
  rcases hb p hp with ep|⟨q,hq,hp⟩
  · obtain ⟨q,hq,hp⟩ := hg p ep
    have nq : q ∉ S := fun hq' => disjoint_left.mp hd hq' (hu hq)
    exact ⟨q,mem_union_right _ hq, by simpa only [ite_eq_right nq] using hp⟩
  exact ⟨q,mem_union_left _ hq,by simpa only [ite_eq_left hq] using hp⟩

def Avoids (B : Finset ℕ) (n : ℕ) : Prop :=
  Even n ∧ ∀ b ∈ B, ¬ (n-b).Prime

lemma progression (B S : Finset ℕ) (r : ℕ → ℕ) (Y : ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ p ≤ Y) (h2 : 2 ∉ S)
    (hb : ∀ b ∈ B, b ≤ Y) (hc : ∀ b ∈ B, Covered S r b) :
    ∃ a : ℕ, a < 2 * ∏ p ∈ S, p ∧
      ∀ n : ℕ, 2*Y < n → n ≡ a [MOD 2 * ∏ p ∈ S, p] → Avoids B n := by
  let D := insert 2 S
  let f := Function.update r 2 0
  have prime : ∀ p ∈ D, Nat.Prime p := by
    intro p h
    rcases mem_insert.mp h with rfl|h
    · exact Nat.prime_two
    · exact (hp p h).1
  have hn : ∀ i ∈ D, i ≠ 0 := fun i hi => (prime i hi).ne_zero
  have pp : (D : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun i hi j hj ij => (Nat.coprime_primes (prime i hi) (prime j hj)).mpr ij
  let a := Nat.chineseRemainderOfFinset f id D hn pp
  rw [show 2 * ∏ p ∈ S, p = ∏ p ∈ D, id p by simp [D,prod_insert h2]]
  refine ⟨a.val,Nat.chineseRemainderOfFinset_lt_prod _ _ hn pp,?_⟩
  intro n hy he
  have eq (q) (hq : q ∈ D) : n ≡ f q [MOD q] :=
    (he.of_dvd (dvd_prod_of_mem id hq)).trans (a.property q hq)
  constructor
  · have h := eq 2 (mem_insert_self _ _)
    rw [show f 2 = 0 by simp [f]] at h
    exact even_iff_two_dvd.mpr (Nat.modEq_zero_iff_dvd.mp h)
  intro b hbb hprime
  obtain ⟨q,hq,heq⟩ := hc b hbb
  have hr := eq q (mem_insert_of_mem hq)
  rw [show f q = r q from Function.update_of_ne (ne_of_mem_of_not_mem hq h2) _ _] at hr
  have nb := hb b hbb
  have hdiv := (Nat.modEq_iff_dvd' (show b ≤ n by omega)).mp (heq.trans hr.symm)
  have hle := (hp q hq).2
  exact ((hp q hq).1.ne_one ((Nat.dvd_prime hprime).mp hdiv |>.resolve_right (by omega)))

def smallPrimes (m : ℕ) := m.primesLE.erase 2

lemma small_wheel {m : ℕ} (hm : 2 ≤ m) :
    log m * wheel (smallPrimes m) ≤ 2 := by
  have h := harmonic_wheel m
  have h2 := Nat.mem_primesLE.mpr ⟨hm,Nat.prime_two⟩
  have he : wheel m.primesLE = (1 - (2:ℝ)⁻¹)*wheel (smallPrimes m) := by
    unfold wheel smallPrimes
    simpa using (mul_prod_erase m.primesLE (fun p : ℕ => 1 - (p:ℝ)⁻¹) h2).symm
  rw [he] at h
  linarith

lemma prime_supply {m : ℕ} (hm : 64 ≤ m) :
    2*m ≤ (m^2).primesLE.card := by
  have h : (64:ℝ) ≤ m := by exact_mod_cast hm
  have mp : 0 < (m:ℝ) := by linarith
  have hl : log m ≤ (m:ℝ) / 8 := by
    have h1 := log_le_sub_one_of_pos (show 0 < (m:ℝ)/16 by positivity)
    rw [log_div (by positivity) (by norm_num), show (16:ℝ)=2^4 by norm_num, log_pow] at h1
    norm_num at h1
    linarith [log_two_lt_d9]
  have ht : 4 ≤ m^2 := by nlinarith
  have hp := Chebyshev.pi_ge_of_four_le ht
  rw [Nat.primesLE_card_eq_primeCounting]
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_trans _ hp
  push_cast
  rw [log_pow,le_div_iff₀ (by have : 0 < log m := log_pos (by linarith); positivity)]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hl mp.le,
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (sq_nonneg (m:ℝ))]

lemma log64 {m : ℕ} (hm : 64 ≤ m) : 4 ≤ log (m:ℝ) := by
  have ht : (2:ℝ)^6 ≤ m := by norm_num; exact_mod_cast hm
  have h := log_le_log (by norm_num) ht
  rw [log_pow] at h
  norm_num at h
  linarith [log_two_gt_d9]

def stock (m : ℕ) := (m^2).primesLE \ m.primesLE

lemma room {m : ℕ} (hm : 64 ≤ m) (B : Finset ℕ) (hc : B.card ≤ (m^2).primesLE.card) :
    (B.card:ℝ) * wheel (smallPrimes m) ≤ (stock m).card := by
  have ha := prime_supply hm
  have hb : m.primesLE.card ≤ m := by
    rw [Nat.primesLE_eq_filter_Icc_one]
    exact (card_filter_le _ _).trans (by simp)
  have hh : B.card ≤ 2*(stock m).card := by
    unfold stock
    rw [card_sdiff_of_subset (Nat.primesLE_mono (show m ≤ m^2 by nlinarith))]
    omega
  have hs := small_wheel (show 2 ≤ m by omega)
  have hn : 0 ≤ wheel (smallPrimes m) :=
    wheel_nn (fun _ h => (Nat.mem_primesLE.mp (mem_erase.mp h).2).2)
  have hw : wheel (smallPrimes m) ≤ 1/2 := by nlinarith [log64 hm]
  nlinarith [show (B.card:ℝ) ≤ 2 * (stock m).card by exact_mod_cast hh]

lemma bank {m Y : ℕ} (hm : 64 ≤ m) (hy : m^2 ≤ Y)
    (B : Finset ℕ) (hb : ∀ b ∈ B, b ≤ Y) (hB : B.card ≤ (m^2).primesLE.card) :
    ∃ a d : ℕ, a < d ∧
      log d ≤ log 2 + (m:ℝ)*log m + 4*B.card ∧
      ∀ n : ℕ, 2*Y < n → n ≡ a [MOD d] → Avoids B n := by
  let S := smallPrimes m
  have hs : ∀ q ∈ S, Nat.Prime q :=
    fun _ h => (Nat.mem_primesLE.mp (mem_erase.mp h).2).2
  have hd : Disjoint S (stock m) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_erase.mp h).2
  obtain ⟨U,r,hu,hcard,hc⟩ := join_cover B S (stock m) hs hd (room hm B hB)
  have ps : ∀ q ∈ S, q.Prime ∧ q ≤ m := by
    intro q h
    exact (Nat.mem_primesLE.mp (mem_erase.mp h).2).symm
  have pu : ∀ q ∈ U, q.Prime ∧ q ≤ m^2 := by
    intro q h
    exact (Nat.mem_primesLE.mp (mem_sdiff.mp (hu h)).1).symm
  have hp : ∀ q ∈ S ∪ U, q.Prime ∧ q ≤ Y := by
    intro q h
    rcases mem_union.mp h with h|h
    · exact ⟨hs q h, (ps q h).2.trans (by nlinarith)⟩
    exact ⟨(pu q h).1, (pu q h).2.trans hy⟩
  have h2 : 2 ∉ S ∪ U := by
    intro h
    rcases mem_union.mp h with h|h
    · exact notMem_erase _ _ h
    exact (mem_sdiff.mp (hu h)).2 (Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩)
  obtain ⟨a,ha,hmain⟩ := progression B (S ∪ U) r Y hp h2 hb hc
  refine ⟨a,_,ha,?_,hmain⟩
  have pro : 0 < ∏ p ∈ S ∪ U, p := prod_pos fun p h => (hp p h).1.pos
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity),Nat.cast_prod,
    log_prod (fun x h => Nat.cast_ne_zero.mpr (hp x h).1.ne_zero),sum_union (hd.mono_right hu)]
  have es : (∑ p ∈ S, log p) ≤ (m:ℝ)*log m := by
    have h : S ⊆ Icc 1 m := fun p h => mem_Icc.mpr ⟨(hs p h).pos,(ps p h).2⟩
    have ec : S.card ≤ m := (card_le_card h).trans (by simp)
    apply le_trans (b := ∑ _ ∈ S, log m)
    · exact sum_le_sum fun p h => log_le_log (by exact_mod_cast (hs p h).pos)
        (by exact_mod_cast (ps p h).2)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ec) (log_natCast_nonneg _)
  have eu : (∑ p ∈ U, log p) ≤ 4*B.card := by
    apply le_trans (b := ∑ _ ∈ U, log ((m:ℝ)^2))
    · exact sum_le_sum fun p h => log_le_log (by exact_mod_cast (pu p h).1.pos)
        (by exact_mod_cast (pu p h).2)
    rw [sum_const,nsmul_eq_mul,log_pow,Nat.cast_ofNat]
    have hs' : log m * wheel S ≤ 2 := small_wheel (by omega)
    have k := mul_le_mul_of_nonneg_right hcard (log_natCast_nonneg m)
    linarith [mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg (α:=ℝ) B.card)]
  linarith

lemma log_sqrt_eventually :
    ∀ᶠ x : ℝ in atTop, log x ≤ sqrt x / 2 := by
  filter_upwards [(isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).bound
    (show (0:ℝ)<1/2 by norm_num), eventually_ge_atTop 1] with x hx hx'
  rw [Real.norm_of_nonneg (log_nonneg hx'),Real.norm_of_nonneg
    (Real.rpow_nonneg (by linarith : 0 ≤ x) _),← sqrt_eq_rpow] at hx
  linarith

lemma cost_limit : ∀ᶠ m : ℕ in atTop,
    (log 2 + (m:ℝ)*log m + 4*(m^2).primesLE.card)*log m ≤ 4*(m:ℝ)^2 := by
  have t : Tendsto (fun m : ℕ => (m:ℝ)^2) atTop atTop :=
    by simpa only [sq] using (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_atTop₀ tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (Chebyshev.eventually_primeCounting_le
    (show (0:ℝ)<1/10 by norm_num)),
    tendsto_natCast_atTop_atTop.eventually log_sqrt_eventually,
    eventually_ge_atTop 64] with m hp hlog hm
  have ml := log64 hm
  have mm : (64:ℝ) ≤ m := by exact_mod_cast hm
  rw [← Nat.cast_pow, Nat.floor_natCast,Nat.cast_pow,log_pow] at hp
  push_cast at hp
  have hq := (le_div_iff₀ (by linarith : (0:ℝ)< 2*log m)).mp hp
  have hf : log 4 ≤ (14:ℝ)/10 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    push_cast
    linarith [log_two_lt_d9]
  have hs : log (m:ℝ) ^ 2 ≤ m / 4 := by
    nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) m)]
  have ht : log 2 * log m ≤ (m:ℝ) := by
    nlinarith [log_two_lt_d9, log_le_self (Nat.cast_nonneg (α:=ℝ) m)]
  rw [Nat.primesLE_card_eq_primeCounting]
  linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_right hf (sq_nonneg (m:ℝ)),show (m:ℝ) ≤ (m:ℝ)^2/4 by nlinarith]

lemma interval_hit {d a : ℕ} (ha : a < d) (X : ℕ) :
    ∃ n : ℕ, X < n ∧ n ≤ X + d ∧ n ≡ a [MOD d] := by
  have he := Nat.div_add_mod X d
  have hd := Nat.mod_lt X (show d > 0 by omega)
  by_cases h : X % d < a
  · exact ⟨d*(X/d)+a,by omega,by omega,by simp [Nat.ModEq]⟩
  · exact ⟨d*(X/d+1)+a,by rw [mul_add,mul_one];omega,
      by rw [mul_add,mul_one];omega,by simp [Nat.ModEq]⟩

def size (X : ℕ) : ℕ := ⌊sqrt (log X * log (log X) / 16)⌋₊

lemma large_size : Tendsto size atTop atTop := by
  have h : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_nat_floor_atTop.comp (tendsto_sqrt_atTop.comp
    ((h.atTop_mul_atTop₀ (tendsto_log_atTop.comp h)).atTop_div_const (by norm_num : (0:ℝ)<16)))

lemma size_bounds {X : ℕ} (hm : 64 ≤ size X)
    (hl : 32 ≤ log (log X)) (hr : log X ≤ sqrt X / 2) :
    let m := size X
    (log X * log (log X) / 20 ≤ (m:ℝ)^2) ∧ 2*m^2 ≤ X ∧
      8 * (m:ℝ)^2 ≤ log X * log m := by
  let m := size X
  have mm : (64:ℝ) ≤ m := by exact_mod_cast hm
  have nn := log_natCast_nonneg X
  have nh : 0 ≤ log (log X) := by linarith
  have hh : 0 ≤ log X * log (log X)/16 := by positivity
  have h1 : (m:ℝ) ≤ sqrt (log X * log (log X)/16) := Nat.floor_le (sqrt_nonneg _)
  have h2 : sqrt (log X * log (log X)/16) < (m:ℝ) + 1 := Nat.lt_floor_add_one _
  have hu : (m:ℝ)^2 ≤ log X * log (log X)/16 := by
    nlinarith [sq_sqrt hh]
  have low : log X * log (log X) / 20 ≤ (m:ℝ)^2 := by
    nlinarith [(sqrt_lt hh (by positivity : (0:ℝ) ≤ m+1)).mp h2]
  refine ⟨low,?_,?_⟩
  · have up : log X ^ 2 ≤ (X:ℝ)/4 := by
      nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) X)]
    change 2*m^2 ≤ X
    have he : 2*(m:ℝ)^2 ≤ X := by nlinarith [log_le_self nn]
    exact_mod_cast he
  · have lt : log X ≤ (m:ℝ)^2 := by nlinarith
    have lp : 0 < log X := by linarith [log_le_self nn]
    have e := log_le_log lp lt
    rw [log_pow,Nat.cast_ofNat] at e
    change 8 * (m:ℝ)^2 ≤ log X * log m
    nlinarith

lemma eventual_scale : ∀ᶠ X : ℕ in atTop,
    let m := size X
    64 ≤ m ∧ log X * log (log X) / 20 ≤ (m:ℝ)^2 ∧ 2*m^2 ≤ X ∧
      (log 2 + (m:ℝ)*log m + 4*(m^2).primesLE.card)*2 ≤ log X := by
  have h : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [large_size.eventually (eventually_ge_atTop 64),large_size.eventually cost_limit,
    (tendsto_log_atTop.comp h).eventually (eventually_ge_atTop 32),
    tendsto_natCast_atTop_atTop.eventually log_sqrt_eventually] with X hm hc hl hs
  obtain ⟨h1,h2,h3⟩ := size_bounds hm hl hs
  refine ⟨hm,h1,h2,?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < log (size X) by linarith [log64 hm])
  linarith

theorem short_period :
    ∀ᶠ X : ℕ in atTop, ∀ B : Finset ℕ, (∀ b ∈ B, 2*b ≤ X) →
      B.card ≤ ((size X)^2).primesLE.card →
        ∃ a d : ℕ, a < d ∧ d^2 ≤ X ∧
        ∀ n : ℕ, X < n → n ≡ a [MOD d] → Avoids B n := by
  filter_upwards [eventual_scale,eventually_ge_atTop 1] with X hx Xp
  obtain ⟨hm,_,hX,hcost⟩ := hx
  intro B hb hB
  obtain ⟨a,d,ha,hd,hmain⟩ := bank (Y:=X/2) hm (by omega)
    B (fun b h => by have := hb b h;omega) hB
  refine ⟨a,d,ha,?_,fun n hn => hmain n (by omega)⟩
  have dp : 0 < d := by omega
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow,← log_le_log_iff (by positivity) (by positivity), log_pow,Nat.cast_ofNat]
  linarith [show (B.card:ℝ) ≤ ((size X)^2).primesLE.card by exact_mod_cast hB]

def Barrier (y : ℝ) (n : ℕ) : Prop :=
  Even n ∧ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p+q = n → y < p

theorem residue_obstruction :
    ∀ᶠ X : ℕ in atTop, ∃ a d : ℕ, a < d ∧ d^2 ≤ X ∧
      ∀ n : ℕ, X < n → n ≡ a [MOD d] →
        Barrier (log X * log (log X) / 20) n := by
  filter_upwards [eventual_scale,short_period] with X hx hc
  obtain ⟨_,hl,hy,_⟩ := hx
  let B := ((size X)^2).primesLE
  have bound : ∀ b ∈ B, 2*b ≤ X := fun b h =>
    (Nat.mul_le_mul_left 2 (Nat.mem_primesLE.mp h).1).trans hy
  obtain ⟨a,d,ha,hd,h⟩ := hc B bound le_rfl
  refine ⟨a,d,ha,hd,?_⟩
  intro n hn he
  obtain ⟨ev,avoid⟩ := h n hn he
  refine ⟨ev,?_⟩
  intro p q hp hq ep
  apply lt_of_le_of_lt hl
  have : (size X)^2 < p := by
    by_contra! hh
    exact avoid p (Nat.mem_primesLE.mpr ⟨hh,hp⟩) (by rwa [←ep,Nat.add_sub_cancel_left])
  exact_mod_cast this

theorem short_interval :
    ∀ᶠ X : ℕ in atTop, ∀ M : ℕ, X ≤ M →
      ∃ n : ℕ, M < n ∧ (n-M)^2 ≤ X ∧ Barrier (log X * log (log X) / 20) n := by
  filter_upwards [residue_obstruction] with X hx
  obtain ⟨a,d,ha,hd,h⟩ := hx
  intro M hm
  obtain ⟨n,h1,h2,h3⟩ := interval_hit ha M
  exact ⟨n,h1,(Nat.pow_le_pow_left (by omega : n-M ≤ d) 2).trans hd,
    h n (hm.trans_lt h1) h3⟩

theorem necessary_exponent {C A : ℝ} (hc : 0 < C)
    (h : ∀ n : ℕ, 3 ≤ n →
      ∃ p : ℕ, p.Prime ∧ p ≤ 2 * n ∧ (2 * n - p).Prime ∧
        (p : ℝ) ≤ C * (Real.log ((2 * n : ℕ) : ℝ)) ^ A) :
    1 < A := by
  by_contra! ha
  have t : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X,hh,h6,hl,hl2⟩ := (short_interval.and ((eventually_ge_atTop 6).and
    ((t.eventually (eventually_ge_atTop 1)).and
      ((tendsto_log_atTop.comp t).eventually (eventually_ge_atTop (40*C)))))).exists
  obtain ⟨N,hx,hu,ev,hb⟩ := hh X le_rfl
  obtain ⟨m,hm⟩ := ev
  rw [← two_mul] at hm
  obtain ⟨p,hp,hp',hq,he⟩ := h m (by omega)
  have H := hb p _ hp hq (by omega)
  have pos : (0:ℝ) < X := by exact_mod_cast (show X > 0 by omega)
  have l : 1 ≤ log ((2*m:ℕ):ℝ) :=
    hl.trans (log_le_log pos (by exact_mod_cast (by omega : X ≤ 2*m)))
  have u : log ((2*m:ℕ):ℝ) ≤ 2*log X := by
    have bd : N ≤ 2*X := by nlinarith [show N-X ≤ (N-X)^2 by nlinarith, Nat.sub_add_cancel hx.le]
    rw [← hm]
    have le := log_le_log (by exact_mod_cast (show N > 0 by omega : N > 0))
      (by exact_mod_cast bd : (N:ℝ) ≤ 2*(X:ℝ))
    rw [log_mul (by norm_num) pos.ne'] at le
    linarith [log_two_lt_d9]
  have ub := he.trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_self_of_one_le l ha).trans u) hc.le)
  change 40*C ≤ log (log X) at hl2
  nlinarith [mul_le_mul_of_nonneg_left hl2 (log_natCast_nonneg X)]

end GoldbachBarrier
end

#print axioms GoldbachBarrier.short_period
#print axioms GoldbachBarrier.residue_obstruction
#print axioms GoldbachBarrier.short_interval
#print axioms GoldbachBarrier.necessary_exponent
