import PrimePairSieve
open Finset Filter Real
noncomputable section
namespace PrimePairSieve

def loss (n : ℕ) := ∏ q ∈ n.primeFactors, (euler q)^2

lemma euler_range {q : ℕ} (hq : q.Prime) : 1 ≤ euler q ∧ (euler q)^4 ≤ 30/(q:ℝ)+1 := by
  have h : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have eqn : ((q:ℝ) - 1) * euler q = q := by
    unfold euler
    rw [← div_eq_mul_inv,div_eq_iff (by
      have : (q:ℝ)⁻¹ ≤ 1/2 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by simpa using hq.two_le)
      linarith)]
    field_simp
  have h2 := (euler_bounds hq).2
  have h1 : 1 ≤ euler q := by nlinarith
  refine ⟨h1,?_⟩
  rw [← sub_le_iff_le_add,le_div_iff₀ (by linarith : (0:ℝ)<q)]
  calc
    _ = (euler q)*((euler q)^3 + (euler q)^2 + euler q + 1) := by
      linear_combination ((euler q)^3 + (euler q)^2 + euler q + 1)*eqn
    _ ≤ 30 := by
      have h3 := pow_le_pow_left₀ (by linarith : 0 ≤ euler q) h2 3
      have h4 := pow_le_pow_left₀ (by linarith : 0 ≤ euler q) h2 2
      nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ euler q)]

lemma loss_expand (n : ℕ) :
    loss n ^ 2 ≤ ∑ S ∈ n.primeFactors.powerset, ∏ q ∈ S, (30:ℝ)/q := by
  rw [loss,← prod_pow,← prod_add_one]
  apply prod_le_prod₀ (fun _ _ => sq_nonneg _)
  intro q h
  rw [← pow_mul]
  exact (euler_range (Nat.mem_primeFactors.mp h).1).2

def divisorCap := exp (30 * ∑' n : ℕ, 1 / (n:ℝ)^2)

lemma cap_pos : 0 < divisorCap := exp_pos _

lemma loss_row {i Z : ℕ} (hi : i ∈ range Z) :
    loss (i+1) ^ 2 ≤ ∑ S ∈ Z.primesLE.powerset,
      if period S ∣ i+1 then ∏ q ∈ S, (30:ℝ)/q else 0 := by
  apply (loss_expand _).trans
  have hs : (i+1).primeFactors ⊆ Z.primesLE := by
    intro q h
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
    exact Nat.mem_primesLE.mpr ⟨le_trans (Nat.le_of_dvd (by omega) hd) (mem_range.mp hi),hp⟩
  rw [← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg _ (fun S _ _ => prod_nonneg (fun q _ => by positivity))
  intro S H
  have h := mem_powerset.mp H
  exact mem_filter.mpr ⟨mem_powerset.mpr (h.trans hs),
    (prod_dvd_prod_of_subset S _ (fun q => q) h).trans (Nat.prod_primeFactors_dvd _)⟩

lemma loss_column (Z : ℕ) (S : Finset ℕ) :
    (∑ i ∈ range Z, if period S ∣ i+1 then ∏ q ∈ S, (30:ℝ)/q else 0) ≤
      Z * ∏ q ∈ S, (30:ℝ)/(q:ℝ)^2 := by
  rw [← sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right Nat.cast_div_le
    (prod_nonneg (fun q _ => by positivity))).trans
  rw [period,Nat.cast_prod,prod_div_distrib,prod_div_distrib,prod_pow]
  exact le_of_eq (by ring)

theorem loss_average (Z : ℕ) : (∑ i ∈ range Z, loss (i+1) ^ 2) ≤ Z * divisorCap := by
  apply (sum_le_sum (fun i h => loss_row h)).trans
  rw [sum_comm]
  apply (sum_le_sum (fun S _ => loss_column Z S)).trans
  rw [← mul_sum,← prod_add_one]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (prod_le_prod₀ (fun q _ => by positivity) (fun q _ => Real.add_one_le_exp _)).trans
  rw [← Real.exp_sum,divisorCap,exp_le_exp]
  have s := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).sum_le_tsum
    Z.primesLE (fun i _ => by positivity)
  simpa only [mul_sum,← mul_div_assoc,mul_one] using
    mul_le_mul_of_nonneg_left s (show (0:ℝ) ≤ 30 by norm_num)

def active (Y n : ℕ) : Finset ℕ := ((Y.primesLE.erase 2).erase 3) \ n.primeFactors

lemma active_rule {Y n q : ℕ} (hn : n ≠ 0) (h : q ∈ active Y n) :
    q ≤ Y ∧ Allowed (fun p => n%p) q := by
  obtain ⟨ht,he⟩ := mem_sdiff.mp h
  have hp : q ∈ pool Y 2 := mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp ht).2).1,ht⟩
  obtain ⟨pr,hl,hq,_⟩ := pool_char hp
  have hnq : ¬q ∣ n := fun hd => he (Nat.mem_primeFactors.mpr ⟨pr,hd,hn⟩)
  exact ⟨hq,pr,hl,Nat.pos_of_ne_zero (fun h => hnq (Nat.dvd_of_mod_eq_zero h)),
    Nat.mod_lt _ pr.pos⟩

lemma full_mass {Y n : ℕ} (hy : 1 < Y) (hn : n ≠ 0) :
    log Y ^ 2 ≤ 32 * loss n * mass (active Y n) (Y^8) := by
  let S := (Y.primesLE.erase 2).erase 3
  let Q := active Y n
  have h1 : Y.primesLE.erase 2 ⊆ Y.primesLE := erase_subset _ _
  have h2 : S ⊆ Y.primesLE := (erase_subset _ _).trans h1
  have h3 : Q ⊆ S := sdiff_subset
  have h4 : S \ Q ⊆ n.primeFactors := by
    intro q h
    exact by_contra fun h' => (mem_sdiff.mp h).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,h'⟩)
  have h5 : ∀ q ∈ Q, 5 ≤ q := fun _ h => (active_rule hn h).2.2.1
  have hu : log Y ≤ 4 * ∏ q ∈ S, euler q := by
    unfold S
    linarith [harmonic_wheel Y,erase_cost Y _ (Subset.refl Y.primesLE) 2,erase_cost Y _ h1 3]
  have hh : (∏ q ∈ S \ Q, euler q)^2 ≤ loss n := by
    rw [← prod_pow]
    exact prod_le_prod_of_subset_of_one_le₀ h4 (fun _ _ => sq_nonneg _) fun q h _ =>
      one_le_pow₀ (euler_range (Nat.mem_primeFactors.mp h).1).1
  have hl : (∏ q ∈ Q, euler q)^2 ≤ total Q := by
    rw [← prod_pow]
    exact prod_le_prod₀ (fun _ _ => sq_nonneg _) fun q h => rate_euler (h5 q h)
  have he := trunc_keeps_half hy (h3.trans h2) h5
  have k := mul_le_mul hh (hl.trans he) (sq_nonneg _) ((sq_nonneg _).trans hh)
  have hsq := pow_le_pow_left₀ (log_natCast_nonneg Y) hu 2
  rw [mul_pow,← prod_sdiff h3,mul_pow] at hsq
  apply hsq.trans
  change _ ≤ 32 * loss n * mass Q (Y^8)
  linarith

lemma mass_unit {Y n : ℕ} (hy : 1 < Y) (hn : n ≠ 0) :
    1 ≤ mass (active Y n) (Y^8) := by
  have h : (∅ : Finset ℕ) ∈ trunc (active Y n) (Y^8) := by
    exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by
      simpa [period] using (Nat.one_le_pow 8 Y (by omega))⟩
  have u := single_le_sum (f:=wt) (fun S hs =>
    wt_nn fun _ hq => (active_rule hn (trunc_sub hs hq)).2.2.1) h
  simpa [wt,mass] using u

def medium (X Y : ℕ) := X.primesLE \ Y.primesLE

lemma medium_rule {X Y p : ℕ} (h : p ∈ medium X Y) :
    p.Prime ∧ Y < p ∧ p ≤ X := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp h
  obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp h1
  exact ⟨pr,lt_of_not_ge fun h => h2 (Nat.mem_primesLE.mpr ⟨h,pr⟩),le⟩

def reps (X Y n : ℕ) :=
  ((medium X Y) ×ˢ (medium X Y)).filter (fun t => t.1 + t.2 = n)

lemma reps_rule {X Y n : ℕ} {t : ℕ × ℕ} (h : t ∈ reps X Y n) :
    t.1 ∈ medium X Y ∧ t.2 ∈ medium X Y ∧ t.1+t.2 = n := by
  obtain ⟨h1,h2⟩ := mem_filter.mp h
  exact ⟨(mem_product.mp h1).1,(mem_product.mp h1).2,h2⟩

lemma reps_total (X Y : ℕ) :
    (∑ i ∈ range (2*X), (reps X Y (i+1)).card) = (medium X Y).card ^ 2 := by
  let T := medium X Y ×ˢ medium X Y
  have pos : ∀ t ∈ T, 0 < t.1+t.2 ∧ t.1+t.2 ≤ 2*X := by
    intro t h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨_,pa,qa⟩ := medium_rule ha
    obtain ⟨_,_,qb⟩ := medium_rule hb
    omega
  have e (i : ℕ) : reps X Y (i+1) = T.filter (fun t => t.1+t.2-1 = i) := by
    apply filter_congr
    intro t h
    have := pos t h
    omega
  simp_rw [e]
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
  · simp [T,sq]
  intro t ht
  have := pos t ht
  exact mem_range.mpr (by omega)

lemma reps_sieve {X Y n : ℕ} (hn : n ≠ 0) :
    ((reps X Y n).card:ℝ) * (mass (active Y n) (Y^8))^2 ≤
      ((X+1:ℕ):ℝ) * mass (active Y n) (Y^8) + ((Y^8:ℕ):ℝ)^4 := by
  let A := (reps X Y n).image Prod.fst
  have eq : A.card = (reps X Y n).card := by
    apply card_image_iff.mpr
    intro s hs t ht h
    have a := (reps_rule hs).2.2
    have b := (reps_rule ht).2.2
    exact Prod.ext h (by omega)
  rw [← eq]
  apply large_sieve (a:=fun p => n%p) (fun _ h => (active_rule hn h).2)
  · intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact mem_range.mpr (Nat.lt_succ_of_le (medium_rule (reps_rule ht).1).2.2)
  intro p hp q hq
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
  obtain ⟨s,u,e⟩ := reps_rule ht
  obtain ⟨le,hpr,lq,_⟩ := active_rule hn hq
  have nd {r : ℕ} (hr : r ∈ medium X Y) : ¬ q ∣ r := by
    obtain ⟨pr,gt,_⟩ := medium_rule hr
    intro dv
    have := (Nat.dvd_prime pr).mp dv
    omega
  refine ⟨fun h => nd s (Nat.dvd_of_mod_eq_zero h),?_⟩
  intro h
  have hh : t.1 + t.2 ≡ t.1 + 0 [MOD q] := by
    rw [e,Nat.add_zero]
    exact Eq.symm h
  exact nd u (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hh))

def score (X Y n : ℕ) := ((reps X Y n).card:ℝ) * log Y ^ 2

lemma score_bound {X Y n : ℕ} (hy : 1 < Y) (hx : Y^32 ≤ X) (hn : n ≠ 0) :
    score X Y n ≤ 96 * X * loss n := by
  let M := mass (active Y n) (Y^8)
  have hm1 : 1 ≤ M := mass_unit hy hn
  have cost : (((Y^8:ℕ):ℝ))^4 ≤ (X:ℝ) := by
    rw [← Nat.cast_pow,← pow_mul]
    exact_mod_cast hx
  have hxp : 1 ≤ (X:ℝ) := by exact_mod_cast le_trans (Nat.one_le_pow 32 Y (by omega)) hx
  have step : ((reps X Y n).card:ℝ)*M ≤ 3*X := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < M)
    rw [mul_assoc,← sq]
    apply (reps_sieve hn).trans
    rw [Nat.cast_add,Nat.cast_one]
    change ((X:ℝ)+1)*M + _ ≤ 3*X*M
    nlinarith
  have nn : 0 ≤ loss n := prod_nonneg (fun _ _ => sq_nonneg _)
  unfold score
  apply (mul_le_mul_of_nonneg_left (full_mass hy hn) (Nat.cast_nonneg _)).trans
  change _ * (_ * M) ≤ _
  linarith [mul_le_mul_of_nonneg_right step nn]

theorem score_second_moment {X Y : ℕ} (hy : 1 < Y) (hx : Y^32 ≤ X) :
    (∑ i ∈ range (2*X), score X Y (i+1)^2) ≤ 18432 * divisorCap * (X:ℝ)^3 := by
  have e := loss_average (2*X)
  push_cast at e
  calc
    _ ≤ ∑ i ∈ range (2*X), ((96:ℝ)*X)^2*loss (i+1)^2 := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by unfold score; positivity)
        (score_bound hy hx (Nat.succ_ne_zero i)) _
    _ ≤ _ := by
      rw [← mul_sum]
      linarith [mul_le_mul_of_nonneg_left e (sq_nonneg ((96:ℝ)*X))]

lemma binom_count {n : ℕ} (h : 2 < n) :
    n.centralBinom ≤ (2*n)^(medium (2*n) n).card *
      ((2*n)^(2*n).sqrt * 4^(2*n/3)) := by
  let f := fun p => p ^ n.centralBinom.factorization p
  have hpos : 0 < 2*n := by omega
  have bound (p : ℕ) : f p ≤ 2*n := Nat.pow_factorization_choose_le hpos
  have e : n.centralBinom = ∏ p ∈ (2*n).primesLE, f p := by
    rw [← Nat.prod_pow_factorization_centralBinom]
    symm
    apply prod_filter_of_ne
    intro p hp hne
    by_contra hh
    simp [f,Nat.factorization_eq_zero_of_not_prime _ hh] at hne
  rw [e,← prod_sdiff (Nat.primesLE_mono (show n ≤ 2*n by omega))]
  apply Nat.mul_le_mul
  · simpa [medium] using prod_le_prod (s:=medium (2*n) n) (fun p _ => bound p)
  let T := (2*n/3).primesLE
  have sub : T ⊆ n.primesLE := Nat.primesLE_mono (by omega)
  have red : ∏ p ∈ T, f p = ∏ p ∈ n.primesLE, f p := by
    apply prod_subset sub
    intro p hp hn
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    have gt : ¬p ≤ 2*n/3 := fun hl => hn (Nat.mem_primesLE.mpr ⟨hl,pr⟩)
    simp [f,Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul h le (by omega)]
  rw [← red,← prod_filter_mul_prod_filter_not T (fun p => p ≤ (2*n).sqrt)]
  apply Nat.mul_le_mul
  · apply (prod_le_prod (fun p _ => bound p)).trans
    rw [prod_const]
    apply Nat.pow_le_pow_right hpos
    apply le_trans (b:=(Icc 1 (2*n).sqrt).card)
    · apply card_le_card
      intro p hp
      obtain ⟨a,b⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp a).2.one_lt.le,b⟩
    simp
  apply le_trans _ (primorial_le_four_pow _)
  change _ ≤ ∏ p ∈ T, p
  apply le_trans _ (prod_le_prod_of_subset_of_one_le (f:=fun p => p) (filter_subset (fun p => ¬ p ≤ (2*n).sqrt) T)
    (fun p hp _ => (Nat.mem_primesLE.mp hp).2.one_lt.le))
  apply Finset.prod_le_prod
  intro p hp
  obtain ⟨a,b⟩ := mem_filter.mp hp
  have pr := (Nat.mem_primesLE.mp a).2
  exact (Nat.pow_le_pow_right pr.pos (Nat.factorization_choose_le_one
    (Nat.sqrt_lt'.mp (not_le.mp b)))).trans (pow_one _).le

lemma binom_log {n : ℕ} (h : 4 ≤ n) :
    (n:ℝ) * log 4 ≤ log n + (((medium (2*n) n).card:ℝ) * log (2*(n:ℝ)) +
      (((2*n).sqrt:ℝ)*log (2*(n:ℝ)) + ((2*n/3:ℕ):ℝ) * log 4)) := by
  have le := (Nat.four_pow_lt_mul_centralBinom n h).le.trans
    (Nat.mul_le_mul_left n (binom_count (by omega)))
  have top := Nat.cast_le (α:=ℝ) |>.mpr le
  have np : 0 < n := by omega
  push_cast at top
  have lu := log_le_log (by positivity) top
  rw [log_pow,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at lu
  exact lu

lemma dyadic_primes :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ 4 * ((medium (2*n) n).card:ℝ) * log (2*(n:ℝ)) := by
  have t : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop 4,t.eventually
    ((isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).bound
      (show (0:ℝ)<1/64 by norm_num))] with n hn he
  have np : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ log (2*(n:ℝ)) := log_nonneg (by linarith)
  rw [← sqrt_eq_rpow,Real.norm_of_nonneg hl,Real.norm_of_nonneg (sqrt_nonneg _)] at he
  have sq : ((2*n).sqrt:ℝ) ≤ √(2*(n:ℝ)) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [sq]
    exact_mod_cast Nat.sqrt_le (2*n)
  have sq1 : 1 ≤ √(2*(n:ℝ)) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have small : log n + ((2*n).sqrt:ℝ) * log (2*(n:ℝ)) ≤ (n:ℝ)/16 := by
    have g := mul_le_mul (add_le_add sq1 sq) he hl (by positivity)
    have k := sq_sqrt (by positivity : 0 ≤ 2*(n:ℝ))
    linarith [log_le_log (by linarith : 0 < (n:ℝ)) (by linarith : (n:ℝ) ≤ 2*n)]
  have h4 : (6:ℝ)/5 ≤ log 4 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    push_cast
    linarith [log_two_gt_d9]
  have div : ((2*n/3:ℕ):ℝ) ≤ 2*(n:ℝ)/3 := by
    exact Nat.cast_div_le.trans (by push_cast; exact le_rfl)
  linarith [binom_log hn,mul_le_mul_of_nonneg_right div (by linarith : 0 ≤ log 4),
    mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n)]

lemma root_cut {X : ℕ} (hx : 2^32 ≤ X) :
    ∃ Y : ℕ, 1 < Y ∧ Y^32 ≤ X ∧ Y ≤ X/2 ∧ log X ≤ 64 * log Y := by
  obtain ⟨k,h1,h2⟩ := exists_nat_pow_near (x:=X) (by omega) (y:=(2:ℕ)^32) (by decide)
  have kp : 1 ≤ k := by
    by_contra! he
    have : k = 0 := by omega
    rw [this,pow_one] at h2
    omega
  let Y : ℕ := 2^k
  have hy : 2 ≤ Y := le_trans (pow_one 2).ge (Nat.pow_le_pow_right (by omega) kp)
  have he : Y^32 = (2^32)^k := by unfold Y;rw [← pow_mul,← pow_mul,mul_comm]
  have hle : Y^32 ≤ X := he.le.trans h1
  refine ⟨Y,hy,hle,?_,?_⟩
  · have he2 := (Nat.pow_le_pow_right (show 0 < Y by omega) (show 2 ≤ 32 by decide)).trans hle
    have : 2*Y ≤ X := by nlinarith
    omega
  have hlt : X ≤ Y^64 := by
    apply h2.le.trans
    rw [show 64 = 32*2 from rfl,pow_mul,he,← pow_mul (2^32:ℕ) k 2]
    exact Nat.pow_le_pow_right (by positivity : 0 < (2:ℕ)^32) (show k+1 ≤ k*2 by omega)
  have logh := log_le_log (by exact_mod_cast (show 0 < X by omega) : (0:ℝ)<X)
    (by exact_mod_cast hlt : (X:ℝ) ≤ (Y:ℝ)^64)
  rw [log_pow] at logh
  push_cast at logh
  exact logh

def weight (X n : ℕ) := ((reps (2*X) (X/2) n).card:ℝ) * log X ^ 2
def band (X : ℕ) := Ico (2*X) (3*X)
def momentCap := 4096^2 * 18432 * divisorCap * 8
lemma momentCap_pos : 0 < momentCap := by
  have := cap_pos
  unfold momentCap
  positivity

lemma band_second {X : ℕ} (hx : 2^32 ≤ X) :
    (∑ i ∈ band X, weight X (i+1) ^ 2) ≤ momentCap * (X:ℝ)^3 := by
  obtain ⟨Y,hy,h1,h2,h3⟩ := root_cut hx
  have le (n : ℕ) : weight X n ≤ 4096 * score (2*X) Y n := by
    have sub : medium (2*X) (X/2) ⊆ medium (2*X) Y := by
      intro p h
      obtain ⟨ha,hb⟩ := mem_sdiff.mp h
      exact mem_sdiff.mpr ⟨ha,fun hc => hb (Nat.primesLE_mono h2 hc)⟩
    have sub' : reps (2*X) (X/2) n ⊆ reps (2*X) Y n :=
      filter_subset_filter _ (product_subset_product sub sub)
    have w := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card sub')
    unfold weight score
    apply (mul_le_mul w (pow_le_pow_left₀ (log_natCast_nonneg X) h3 2)
      (sq_nonneg _) (Nat.cast_nonneg _)).trans
    exact le_of_eq (by ring)
  have sub : band X ⊆ range (2*(2*X)) := by
    intro i hi
    have := mem_Ico.mp hi
    exact mem_range.mpr (by omega)
  have e := score_second_moment hy (show Y^32 ≤ 2*X by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at e
  apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans
  apply (sum_le_sum (fun i _ => pow_le_pow_left₀ (by unfold weight; positivity) (le (i+1)) 2)).trans
  simp_rw [mul_pow,← mul_sum]
  unfold momentCap
  linarith

def box (X : ℕ) (A B : Finset ℕ) :=
  A ⊆ medium (2*X) (X/2) ∧ B ⊆ medium (2*X) (X/2) ∧
  (∀ p ∈ A, ∀ q ∈ B, 2*X < p+q ∧ p+q ≤ 3*X) ∧
  (X:ℝ) ≤ 16*A.card*log X ∧ (X:ℝ) ≤ 16*B.card*log X

lemma boxes : ∀ᶠ X : ℕ in atTop, ∃ A B, box X A B := by
  filter_upwards [eventually_ge_atTop 8,dyadic_primes,
    (Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0)).eventually dyadic_primes] with X hx h hh
  let U := medium (2*X) X
  let V := medium (2*(X/2)) (X/2)
  let A := U.filter (fun p => 2*p ≤ 3*X)
  let B := U.filter (fun p => ¬2*p ≤ 3*X)
  have lo : log (2*(X:ℝ)) ≤ 2*log X := by
    have hX : (2:ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
    rw [log_mul (by norm_num) (by linarith)]
    linarith [log_le_log (by norm_num) hX]
  have ha : A.card + B.card = U.card := card_filter_add_card_filter_not _
  have big : (X:ℝ) ≤ 8*U.card*log X := by
    exact h.trans (by change 4*(U.card:ℝ)*_ ≤ _; linarith
      [mul_le_mul_of_nonneg_left lo (by positivity : (0:ℝ) ≤ 4*U.card)])
  have sub : U ⊆ medium (2*X) (X/2) := by
    intro p hp
    obtain ⟨a,b⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨a,fun hh => b (Nat.primesLE_mono (Nat.div_le_self X 2) hh)⟩
  have odd : (X:ℝ) ≤ 16*V.card*log X := by
    have hle : (X:ℝ) ≤ 4*((X/2:ℕ):ℝ) := by exact_mod_cast (show X ≤ 4*(X/2) by omega)
    have sm : log (2*((X/2:ℕ):ℝ)) ≤ log X := log_le_log
      (by have : 0 < X/2 := by omega
          positivity) (by exact_mod_cast (show 2*(X/2) ≤ X by omega))
    change ((X/2:ℕ):ℝ) ≤ 4*V.card*_ at hh
    linarith [mul_le_mul_of_nonneg_left sm (Nat.cast_nonneg V.card)]
  have cnt : (A.card:ℝ) + B.card = U.card := by exact_mod_cast ha
  by_cases le : (X:ℝ) ≤ 16*A.card*log X
  · have t : A ⊆ medium (2*X) (X/2) := (filter_subset _ U).trans sub
    refine ⟨A,A,t,t,?_,le,le⟩
    intro p hp q hq
    obtain ⟨s,u⟩ := mem_filter.mp hp
    obtain ⟨t,v⟩ := mem_filter.mp hq
    have := (medium_rule s).2.1
    have := (medium_rule t).2.1
    omega
  have more : (X:ℝ) ≤ 16*B.card*log X := by
    linarith [congrArg (fun c => c * log X) cnt]
  refine ⟨B,V,(filter_subset _ U).trans sub,?_,?_,more,odd⟩
  · intro p hp
    obtain ⟨a,b⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨Nat.primesLE_mono (by omega : 2*(X/2) ≤ 2*X) a,b⟩
  intro p hp q hq
  obtain ⟨s,u⟩ := mem_filter.mp hp
  obtain ⟨_,_,le⟩ := medium_rule s
  obtain ⟨_,l,r⟩ := medium_rule hq
  omega

lemma band_first {X : ℕ} {A B : Finset ℕ} (hb : box X A B) :
    (X:ℝ)^2 / 256 ≤ ∑ i ∈ band X, weight X (i+1) := by
  obtain ⟨s,t,c,a,b⟩ := hb
  have eq : (∑ i ∈ band X, ((A ×ˢ B).filter (fun p => p.1+p.2-1 = i)).card)
      = A.card*B.card := by
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem,card_product]
    intro p hp
    obtain ⟨p1,p2⟩ := mem_product.mp hp
    have := c p.1 p1 p.2 p2
    exact mem_Ico.mpr (by omega)
  have le : A.card * B.card ≤ ∑ i ∈ band X, (reps (2*X) (X/2) (i+1)).card := by
    rw [← eq]
    apply sum_le_sum
    intro i hi
    apply card_le_card
    intro p hp
    obtain ⟨ht,he⟩ := mem_filter.mp hp
    obtain ⟨p1,p2⟩ := mem_product.mp ht
    have := c p.1 p1 p.2 p2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨s p1,t p2⟩,by omega⟩
  have l := Nat.cast_le (α:=ℝ) |>.mpr le
  rw [Nat.cast_mul,Nat.cast_sum] at l
  unfold weight
  rw [← sum_mul]
  linarith [mul_le_mul a b (Nat.cast_nonneg X) ((Nat.cast_nonneg X).trans a),
    mul_le_mul_of_nonneg_right l (sq_nonneg (log X))]

def rich (X : ℕ) := (band X).filter fun i => (X:ℝ)/512 ≤ weight X (i+1)

lemma band_card (X : ℕ) : (band X).card = X := by
  rw [band,Nat.card_Ico]
  omega

lemma rich_sum {X : ℕ} {A B : Finset ℕ} (hb : box X A B) :
    (X:ℝ)^2 / 512 ≤ ∑ i ∈ rich X, weight X (i+1) := by
  let E := (band X).filter fun i => ¬ (X:ℝ)/512 ≤ weight X (i+1)
  have step : (∑ i ∈ E, weight X (i+1)) ≤ (X:ℝ)^2 /512 := by
    apply (sum_le_sum (g:=fun _ => (X:ℝ)/512)
      (fun i h => le_of_not_ge (mem_filter.mp h).2)).trans
    rw [sum_const,nsmul_eq_mul]
    have hc := Nat.cast_le (α:=ℝ) |>.mpr ((show E.card ≤ (band X).card from card_filter_le _ _).trans (band_card X).le)
    change (E.card:ℝ) ≤ X at hc
    linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg X)]
  have eq : (∑ i ∈ rich X, weight X (i+1)) + (∑ i ∈ E, weight X (i+1)) =
      ∑ i ∈ band X, weight X (i+1) := sum_filter_add_sum_filter_not _ _ _
  linarith [band_first hb]

def density : ℝ := 1/(2*512^2*momentCap)

lemma density_pos : 0 < density := by
  have := momentCap_pos
  unfold density
  positivity

theorem rich_count : ∀ᶠ X : ℕ in atTop, 2 * density * X ≤ ((rich X).card:ℝ) := by
  filter_upwards [eventually_ge_atTop (2^32),boxes] with X hx hbox
  obtain ⟨A,B,hb⟩ := hbox
  have c := sum_mul_sq_le_sq_mul_sq (rich X) (fun _ => (1:ℝ)) (fun i => weight X (i+1))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at c
  have e := (pow_le_pow_left₀ (by positivity) (rich_sum hb) 2).trans c
  have h2 : (∑ i ∈ rich X, weight X (i+1)^2) ≤ momentCap*(X:ℝ)^3 := by
    apply le_trans _ (band_second hx)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hxp : 0 < X := by omega
  have mc := momentCap_pos
  unfold density
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (X:ℝ)^3)
  linarith [e.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))]

lemma count_large :
    ∀ᶠ X : ℕ in atTop, (((3*X).primesLE.card:ℝ) * log X) ≤ 6*X := by
  have t : Tendsto (fun X : ℕ => ((3*X:ℕ):ℝ)) atTop atTop :=
    tendsto_atTop_mono (f:=fun X : ℕ => (X:ℝ))
      (fun X => by exact_mod_cast (show X ≤ 3*X by omega)) tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,t.eventually
    (Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1/2 by norm_num))] with X hx h
  have le : (X:ℝ) ≤ ((3*X:ℕ):ℝ) := by exact_mod_cast (show X ≤ 3*X by omega)
  have xp : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  rw [Nat.floor_natCast,le_div_iff₀ (log_pos (lt_of_lt_of_le xp le))] at h
  rw [Nat.primesLE_card_eq_primeCounting]
  apply (mul_le_mul_of_nonneg_left (log_le_log (by linarith) le) (Nat.cast_nonneg _)).trans
  apply h.trans
  have hf : log 4 ≤ (3:ℝ)/2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    push_cast
    linarith [log_two_lt_d9]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg X)]

def covered (X : ℕ) (B : Finset ℕ) :=
  (B ×ˢ (3*X).primesLE).image (fun t => t.1 + t.2 - 1)

def winners (X : ℕ) (B : Finset ℕ) := ((rich X) \ covered X B).image Nat.succ

lemma winner_count :
    ∀ᶠ X : ℕ in atTop, ∀ B : Finset ℕ, (B.card:ℝ) ≤ density*log X/6 →
      density*X ≤ ((winners X B).card:ℝ) := by
  filter_upwards [rich_count,count_large] with X hr hc B hb
  have h := (show (covered X B).card ≤ B.card * (3*X).primesLE.card by
    apply card_image_le.trans
    rw [card_product])
  have t := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_mul] at t
  have cp : ((covered X B).card:ℝ) ≤ density * X := by
    linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) (3*X).primesLE.card),
      mul_le_mul_of_nonneg_left hc density_pos.le]
  have u := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card_sdiff_add_card (s:=rich X) (t:=covered X B))
  rw [Nat.cast_add] at u
  rw [winners,card_image_of_injective _ Nat.succ_injective]
  linarith

def Abundant (X n : ℕ) : Prop :=
  ∃ R : Finset (ℕ × ℕ), (X:ℝ)/512 ≤ (R.card:ℝ) * log X ^ 2 ∧
    ∀ t ∈ R, t.1.Prime ∧ t.2.Prime ∧ X/2 < t.1 ∧ X/2 < t.2 ∧
      t.1 ≤ 2*X ∧ t.2 ≤ 2*X ∧ t.1 + t.2 = n

lemma winner_prop {X n : ℕ} (hx : 8 ≤ X) {B : Finset ℕ} (hn : n ∈ winners X B) :
    2*X < n ∧ n ≤ 3*X ∧ Even n ∧ Abundant X n ∧ ∀ p ∈ B, ¬ (n-p).Prime := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
  obtain ⟨hr,he⟩ := mem_sdiff.mp hi
  obtain ⟨hw,hs⟩ := mem_filter.mp hr
  have bd := mem_Ico.mp hw
  let R := reps (2*X) (X/2) (i+1)
  have rwit : R.Nonempty := by
    by_contra! hh
    change (X:ℝ)/512 ≤ (R.card:ℝ) * log X ^ 2 at hs
    rw [hh,card_empty,Nat.cast_zero,zero_mul] at hs
    have : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    linarith
  obtain ⟨t,ht⟩ := rwit
  obtain ⟨pt,qt,eq⟩ := reps_rule ht
  obtain ⟨pr,lp,_⟩ := medium_rule pt
  obtain ⟨qr,lq,_⟩ := medium_rule qt
  refine ⟨by omega,by omega,?_,⟨R,hs,?_⟩,?_⟩
  · change Even (i+1)
    rw [← eq]
    exact (pr.odd_of_ne_two (by omega)).add_odd (qr.odd_of_ne_two (by omega))
  · intro s hs
    obtain ⟨ha,hb,eq⟩ := reps_rule hs
    obtain ⟨a,b,c⟩ := medium_rule ha
    obtain ⟨d,e,f⟩ := medium_rule hb
    exact ⟨a,d,b,e,c,f,eq⟩
  intro p hB hp
  have := hp.two_le
  apply he
  refine mem_image.mpr ⟨(p,i+1-p),mem_product.mpr ⟨hB,Nat.mem_primesLE.mpr ⟨by omega,hp⟩⟩,?_⟩
  dsimp
  omega

theorem small_bank_window :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      ∀ B : Finset ℕ, (B.card:ℝ) ≤ K*log X → ∃ S : Finset ℕ,
        δ*X ≤ (S.card:ℝ) ∧ ∀ n ∈ S, 2*X < n ∧ n ≤ 3*X ∧ Even n ∧
          Abundant X n ∧ ∀ p ∈ B, ¬ (n-p).Prime := by
  refine ⟨density,density/6,density_pos,by have := density_pos; positivity,?_⟩
  filter_upwards [winner_count,eventually_ge_atTop 8] with X h hx B hb
  exact ⟨winners X B,h B (by linarith),fun _ hn => winner_prop hx hn⟩

def initial (c : ℝ) (X : ℕ) := (⌊log X * (c * log (log X))⌋₊).primesLE

lemma initial_bound {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, ((initial c X).card:ℝ) ≤ 2*c*log X := by
  have l : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ll : Tendsto (fun X : ℕ => c * log (log X)) atTop atTop :=
    (tendsto_log_atTop.comp l).const_mul_atTop hc
  filter_upwards [l.eventually (eventually_gt_atTop 1),ll.eventually (eventually_ge_atTop 1),
    (l.atTop_mul_atTop₀ ll).eventually (Chebyshev.eventually_primeCounting_le
      (show (0:ℝ)<1/2 by norm_num))] with X hx hl hp
  let v := log X * (c * log (log X))
  have le : log X ≤ v := le_mul_of_one_le_right (by linarith) hl
  have low := log_le_log (by linarith : 0 < log X) le
  rw [initial,Nat.primesLE_card_eq_primeCounting]
  apply hp.trans
  rw [div_le_iff₀ (log_pos (lt_of_lt_of_le hx le))]
  have hf : log 4 ≤ (3:ℝ)/2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    push_cast
    linarith [log_two_lt_d9]
  have g := mul_le_mul_of_nonneg_left low (by have := log_natCast_nonneg X; positivity : 0 ≤ 2*c*log X)
  have j := mul_le_mul_of_nonneg_right hf ((log_natCast_nonneg X).trans le)
  unfold v at *
  linarith

lemma log_compare {X n : ℕ} (hx : 3 ≤ X) (hl : 2 ≤ log X) (h : X < n)
    (e : n ≤ 3*X) :
    log n * log (log n) ≤ 4 * log X * log (log X) := by
  have nn : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have e' : (n:ℝ) ≤ (X:ℝ)^2 := by exact_mod_cast (show n ≤ X^2 by nlinarith)
  have up := log_le_log (by linarith : 0 < (n:ℝ)) e'
  rw [log_pow,Nat.cast_ofNat] at up
  have up' := log_le_log (log_pos nn) (by nlinarith : log n ≤ log X ^ 2)
  rw [log_pow,Nat.cast_ofNat] at up'
  linarith [mul_le_mul_of_nonneg_right up (log_nonneg (by linarith : 1 ≤ log X)),
    mul_le_mul_of_nonneg_left up' (log_pos nn).le]

theorem dense_hard_window :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∃ S : Finset ℕ,
      δ*X ≤ (S.card:ℝ) ∧ ∀ n ∈ S, 2*X < n ∧ n ≤ 3*X ∧ Even n ∧ Abundant X n ∧
        ∀ p r : ℕ, p.Prime → r.Prime → p+r = n →
          c * log n * log (log n) < (p:ℝ) := by
  have l : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨δ,K,hδ,hK,h⟩ := small_bank_window
  refine ⟨δ,K/8,hδ,by positivity,?_⟩
  filter_upwards [h,initial_bound (by positivity : 0 < K/2),
    eventually_ge_atTop 3,l.eventually (eventually_ge_atTop 2)] with X hw hb hx hl
  obtain ⟨S,hs,he⟩ := hw (initial (K/2) X) (by linarith)
  refine ⟨S,hs,?_⟩
  intro n hn
  obtain ⟨a,b,d,f,g⟩ := he n hn
  refine ⟨a,b,d,f,?_⟩
  intro p r pp pr eq
  by_contra! le
  have le' : (p:ℝ) ≤ log X * (K/2 * log (log X)) := by
    linarith [mul_le_mul_of_nonneg_left (log_compare hx hl (by omega : X < n) b) hK.le]
  exact g p (Nat.mem_primesLE.mpr ⟨Nat.le_floor le',pp⟩) (by rwa [← eq,Nat.add_sub_cancel_left])


end PrimePairSieve
end
#print axioms PrimePairSieve.loss_average
#print axioms PrimePairSieve.dyadic_primes
#print axioms PrimePairSieve.rich_count
#print axioms PrimePairSieve.small_bank_window
#print axioms PrimePairSieve.dense_hard_window
