import Mathlib
open Finset Filter Real
noncomputable section

namespace PrimePairSieve

def period (S : Finset ℕ) := ∏ q ∈ S, q

def Good (S : Finset ℕ) : Prop := ∀ q ∈ S, Nat.Prime q

lemma positive {S : Finset ℕ} (h : Good S) : 0 < period S :=
  prod_pos fun q hq => (h q hq).pos

lemma factor {S : Finset ℕ} {q : ℕ} (hq : q ∈ S) : q ∣ period S :=
  dvd_prod_of_mem (fun x => x) hq

lemma away {S : Finset ℕ} (h : Good S) {q : ℕ} (hp : q.Prime) (hq : q ∉ S) :
    q.Coprime (period S) :=
  Nat.coprime_prod_right_iff.mpr fun p ht =>
    (Nat.coprime_primes hp (h p ht)).mpr (ne_of_mem_of_not_mem ht hq).symm

lemma unique_product {S T : Finset ℕ} (hs : Good S) (ht : Good T)
    (he : period S = period T) : S = T := by
  ext q
  constructor
  · intro h
    by_contra hn
    have ha := away ht (hs q h) hn
    rw [← he] at ha
    exact (hs q h).ne_one (Nat.coprime_iff_gcd_eq_one.mp ha ▸
      (Nat.gcd_eq_left (factor h)).symm)
  · intro h
    by_contra hn
    have ha := away hs (ht q h) hn
    rw [he] at ha
    exact (ht q h).ne_one ((Nat.gcd_eq_left (factor h)).symm.trans ha.gcd_eq_one)

lemma joint (q d : ℕ) (hq : 0 < q) (hd : 0 < d) (h : q.Coprime d) (f g : ℕ → ℝ) :
    (∑ n ∈ range (q*d), f (n % q) * g (n % d)) =
      (∑ i ∈ range q, f i) * ∑ j ∈ range d, g j := by
  let k := fun n : ℕ => (n%q,n%d)
  have hi : Set.InjOn k (range (q*d) : Set ℕ) := by
    intro a ha b hb he
    exact ((Nat.modEq_and_modEq_iff_modEq_mul h).mp
      ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩).eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)
  have he : (range (q*d)).image k = range q ×ˢ range d := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun n _ =>
        mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),mem_range.mpr (Nat.mod_lt _ hd)⟩
    simp [card_image_of_injOn hi]
  have eq := sum_image (f:=fun z : ℕ × ℕ => f z.1 * g z.2) hi
  rw [he,sum_product] at eq
  rw [sum_mul]
  simpa only [k,mul_sum] using eq.symm

def tens (S : Finset ℕ) (f : ℕ → ℕ → ℝ) (n : ℕ) := ∏ q ∈ S, f q (n%q)

lemma tens_mod (S : Finset ℕ) (f : ℕ → ℕ → ℝ) (n : ℕ) :
    tens S f (n % period S) = tens S f n :=
  prod_congr rfl fun q hq => by rw [Nat.mod_mod_of_dvd _ (factor hq)]

lemma complete {S : Finset ℕ} (h : Good S) (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ range (period S), tens S f n) =
      ∏ q ∈ S, ∑ i ∈ range q, f q i := by
  induction S using Finset.induction_on with
  | empty => simp [tens,period]
  | @insert q S hq ih =>
    have hp := h q (mem_insert_self q S)
    have hs : Good S := fun p hv => h p (mem_insert_of_mem hv)
    have eq := joint q (period S) hp.pos (positive hs) (away hs hp hq) (f q) (tens S f)
    simp_rw [tens_mod,ih hs] at eq
    rw [prod_insert hq]
    simpa only [period, tens, prod_insert hq] using eq

lemma interval_sum (f : ℕ → ℝ) (d : ℕ) (hd : 0 < d)
    (rep : ∀ n, f (n % d) = f n) (bound : ∀ n, f n ≤ 1)
    (C : ℝ) (hc : 0 ≤ C) (whole : ∑ n ∈ range d, f n ≤ d*C) (X : ℕ) :
    ∑ n ∈ range X, f n ≤ X*C + d := by
  have rep' (a i : ℕ) : f (d*a+i) = f i := by
    rw [← rep (d*a+i), Nat.mul_add_mod, rep]
  have tile (a : ℕ) : ∑ n ∈ range (d*a), f n ≤ ((d*a : ℕ):ℝ)*C := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ,sum_range_add,Nat.cast_add,add_mul]
      simp_rw [rep']
      exact add_le_add ih whole
  have tail : ∑ n ∈ range (X%d), f n ≤ (d:ℝ) := by
    apply le_trans (sum_le_sum (fun n _ => bound n))
    simpa using (show ((X%d:ℕ):ℝ) ≤ d by exact_mod_cast (Nat.mod_lt X hd).le)
  conv_lhs => rw [← Nat.div_add_mod X d,sum_range_add]
  simp_rw [rep']
  exact add_le_add ((tile _).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.mul_div_le X d) hc)) tail

def rate (q : ℕ) : ℝ := 2 / ((q:ℝ) - 2)
def wt (S : Finset ℕ) : ℝ := ∏ q ∈ S, rate q
def test (a : ℕ → ℕ) (q i : ℕ) : ℝ :=
  if i = 0 ∨ i = a q then -1 else rate q

def Allowed (a : ℕ → ℕ) (q : ℕ) := q.Prime ∧ 5 ≤ q ∧ 0 < a q ∧ a q < q

lemma rate_bounds {q : ℕ} (h : 5 ≤ q) : 0 < rate q ∧ rate q ≤ 1 := by
  have h' : (5:ℝ) ≤ q := by exact_mod_cast h
  unfold rate
  constructor
  · exact div_pos (by norm_num) (by linarith)
  · exact (div_le_iff₀ (by linarith : 0 < (q:ℝ)-2)).mpr (by linarith)

lemma test_values {q : ℕ} {a : ℕ → ℕ} (h : Allowed a q) (F : ℝ → ℝ) :
    (∑ i ∈ range q, F (test a q i)) = 2*F (-1) + ((q:ℝ)-2)*F (rate q) := by
  have eq : (range q).filter (fun i => i = 0 ∨ i = a q) = {0,a q} := by
    have l := h.2.2.2
    ext
    simp
    omega
  have hc : ((range q).filter fun i => i = 0 ∨ i = a q).card = 2 := by
    rw [eq,card_insert_of_notMem (by simpa using h.2.2.1.ne),card_singleton]
  have hd : (((range q).filter fun i => ¬ (i = 0 ∨ i = a q)).card:ℝ) = q - 2 := by
    have t := card_filter_add_card_filter_not (s:=range q) (fun i => i = 0 ∨ i = a q)
    rw [hc,card_range] at t
    exact eq_sub_of_add_eq' (by exact_mod_cast t)
  unfold test
  simp_rw [apply_ite F]
  rw [sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hc,hd,Nat.cast_ofNat]

lemma test_zero {q : ℕ} {a : ℕ → ℕ} (h : Allowed a q) :
    (∑ i ∈ range q, test a q i) = 0 := by
  have e := test_values h id
  simp only [id] at e
  rw [e,rate]
  have hp : (5:ℝ) ≤ q := by exact_mod_cast h.2.1
  rw [mul_div_cancel₀ _ (by linarith)]
  norm_num

lemma test_sq {q : ℕ} {a : ℕ → ℕ} (h : Allowed a q) :
    (∑ i ∈ range q, test a q i * test a q i) = q * rate q := by
  rw [test_values h (fun x => x*x)]
  have hp : (5:ℝ) ≤ q := by exact_mod_cast h.2.1
  have eq : ((q:ℝ)-2)*rate q = 2 := mul_div_cancel₀ _ (by linarith)
  rw [← mul_assoc ((q:ℝ)-2), eq]
  linarith

lemma tens_bound {S : Finset ℕ} {a : ℕ → ℕ} (h : ∀ q ∈ S, Allowed a q) (n : ℕ) :
    |tens S (test a) n| ≤ 1 := by
  unfold tens
  rw [abs_prod]
  apply prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro q hq
  unfold test
  split
  · norm_num
  have e := rate_bounds (h q hq).2.1
  rw [abs_of_pos e.1]
  exact e.2

lemma wt_nn {S : Finset ℕ} (h : ∀ q ∈ S, 5 ≤ q) : 0 ≤ wt S :=
  prod_nonneg fun q hq => (rate_bounds (h q hq)).1.le

def tensorPair (a : ℕ → ℕ) (S T : Finset ℕ) (q i : ℕ) :=
  (if q ∈ S then test a q i else 1) * (if q ∈ T then test a q i else 1)

lemma pair_eq (S T : Finset ℕ) (a : ℕ → ℕ) (n : ℕ) :
    tens (S ∪ T) (tensorPair a S T) n = tens S (test a) n * tens T (test a) n := by
  simp only [tens,tensorPair,prod_mul_distrib,prod_ite_mem,
    inter_eq_right.mpr (show S ⊆ S ∪ T from subset_union_left),
    inter_eq_right.mpr (show T ⊆ S ∪ T from subset_union_right)]

lemma covariance {a : ℕ → ℕ} {S T : Finset ℕ} (h : ∀ q ∈ S ∪ T, Allowed a q) :
    (∑ n ∈ range (period (S ∪ T)), tens S (test a) n * tens T (test a) n) =
      (period (S ∪ T):ℝ) * if S = T then wt S else 0 := by
  have good : Good (S ∪ T) := fun q hq => (h q hq).1
  simp_rw [← pair_eq]
  rw [complete good]
  split
  next he =>
    subst T
    rw [union_idempotent, period,Nat.cast_prod,wt,← prod_mul_distrib]
    apply prod_congr rfl
    intro q hq
    simpa [tensorPair,hq] using test_sq (h q (mem_union_left _ hq))
  next he =>
    rw [mul_zero]
    obtain ⟨q,hq⟩ : ∃ q, ¬ (q ∈ S ↔ q ∈ T) :=
      not_forall.mp (fun hn => he (Finset.ext hn))
    have hu : q ∈ S ∪ T := mem_union.mpr (by tauto)
    apply prod_eq_zero hu
    by_cases hs : q ∈ S
    · have ht : q ∉ T := by tauto
      simpa [tensorPair,hs,ht] using test_zero (h q hu)
    · have ht : q ∈ T := by tauto
      simpa [tensorPair,hs,ht] using test_zero (h q hu)

lemma pair_sum {a : ℕ → ℕ} {S T : Finset ℕ} (h : ∀ q ∈ S ∪ T, Allowed a q)
    {D : ℕ} (hs : period S ≤ D) (ht : period T ≤ D) (X : ℕ) :
    (∑ n ∈ range X, tens S (test a) n * tens T (test a) n) ≤
      X * (if S = T then wt S else 0) + (D:ℝ)^2 := by
  have good : Good (S ∪ T) := fun q hq => (h q hq).1
  have mm : period (S ∪ T) ≤ period S * period T := by
    have e : 0 < period (S ∩ T) := positive
      (fun q hq => good q (mem_union_left _ (mem_inter.mp hq).1))
    have eq : period (S ∪ T) * period (S ∩ T) = period S * period T := prod_union_inter
    exact (Nat.le_mul_of_pos_right _ e).trans_eq eq
  apply le_trans _ (add_le_add le_rfl (show (period (S ∪ T):ℝ) ≤ (D:ℝ)^2 by
    rw [sq];exact_mod_cast mm.trans (Nat.mul_le_mul hs ht)))
  apply interval_sum (fun n => tens S (test a) n * tens T (test a) n) _ (positive good)
    _ _ _ _ (covariance h).le
  · intro n
    rw [← pair_eq,tens_mod,pair_eq]
  · intro n
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact (mul_le_mul (tens_bound (fun q hq => h q (mem_union_left _ hq)) n)
      (tens_bound (fun q hq => h q (mem_union_right _ hq)) n) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · split
    · exact wt_nn fun q hq => (h q (mem_union_left _ hq)).2.1
    · exact le_rfl

def trunc (P : Finset ℕ) (D : ℕ) := P.powerset.filter (fun S => period S ≤ D)
def mass (P : Finset ℕ) (D : ℕ) := ∑ S ∈ trunc P D, wt S
lemma trunc_sub {P S : Finset ℕ} {D : ℕ} (h : S ∈ trunc P D) : S ⊆ P :=
  mem_powerset.mp (mem_filter.mp h).1

lemma count_trunc {P : Finset ℕ} (h : Good P) (D : ℕ) : (trunc P D).card ≤ D := by
  have good (S) (hs : S ∈ trunc P D) : Good S := fun q hq => h q (trunc_sub hs hq)
  have le : (trunc P D).card ≤ (Icc 1 D).card :=
    card_le_card_of_injOn period
      (fun s hs => mem_Icc.mpr ⟨positive (good s hs),(mem_filter.mp hs).2⟩)
      (fun s hs t ht => unique_product (good s hs) (good t ht))
  simpa using le

lemma large_sieve {P : Finset ℕ} {a : ℕ → ℕ} (h : ∀ q ∈ P, Allowed a q)
    (D X : ℕ) (A : Finset ℕ) (ha : A ⊆ range X)
    (avoid : ∀ n ∈ A, ∀ q ∈ P, n%q ≠ 0 ∧ n%q ≠ a q) :
    (A.card:ℝ) * (mass P D)^2 ≤ X * mass P D + (D:ℝ)^4 := by
  let F := fun n => ∑ S ∈ trunc P D, tens S (test a) n
  have he (n) (hn : n ∈ A) : F n = mass P D := by
    apply sum_congr rfl
    intro S hs
    apply prod_congr rfl
    intro q hq
    obtain ⟨h1,h2⟩ := avoid n hn q (trunc_sub hs hq)
    simp [test,h1,h2]
  have hm : (A.card:ℝ) * (mass P D)^2 ≤ ∑ n ∈ range X, (F n)^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg ha (fun i _ _ => sq_nonneg (F i)))
    exact le_of_eq (sum_congr rfl (fun n hn => congrArg (· ^2) (he n hn).symm))
  apply hm.trans
  let T := trunc P D
  have hs (S) (hS : S ∈ T) :
      ∑ n ∈ range X, ∑ U ∈ T, tens S (test a) n * tens U (test a) n ≤
      X * wt S + T.card * (D:ℝ)^2 := by
    rw [sum_comm]
    have b (U) (hU : U ∈ T) : ∀ q ∈ S ∪ U, Allowed a q :=
      fun q hq => h q (union_subset (trunc_sub hS) (trunc_sub hU) hq)
    apply le_trans (sum_le_sum (fun U hU => pair_sum (b U hU)
      (mem_filter.mp hS).2 (mem_filter.mp hU).2 X))
    rw [sum_add_distrib,← mul_sum,sum_ite_eq_of_mem T S (fun _ => wt S) hS,sum_const,nsmul_eq_mul]
  have expand (n : ℕ) : F n ^ 2 = ∑ S ∈ T, ∑ U ∈ T, tens S (test a) n * tens U (test a) n := by
    rw [sq]; exact sum_mul_sum T T _ _
  simp_rw [expand]
  rw [sum_comm]
  apply le_trans (sum_le_sum hs)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  apply add_le_add le_rfl
  have le : (T.card:ℝ) ≤ D := by exact_mod_cast (count_trunc (fun q hq => (h q hq).1) D)
  calc
    _ ≤ (D:ℝ)*(D* (D:ℝ)^2) := by gcongr
    _ = _ := by ring

lemma logs_per_row (P : Finset ℕ) (h : Good P) {n Y : ℕ} (hn : n ∈ range Y) :
    (∑ q ∈ P, if q ∣ n+1 then log q else 0) ≤ log Y := by
  rw [← sum_filter]
  have hp : P.filter (· ∣ n+1) ⊆ (n+1).primeFactors := by
    intro q hq
    obtain ⟨hq,hd⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨h q hq,hd,by omega⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg hp
    (f:=fun q : ℕ => log q) (fun q _ _ => log_natCast_nonneg q))
  rw [← log_prod (fun q hq => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero),
    ← Nat.cast_prod]
  have e := Nat.prod_primeFactors_dvd (n+1)
  exact log_le_log (by exact_mod_cast Nat.pos_of_dvd_of_pos e (Nat.succ_pos n))
    (by exact_mod_cast (Nat.le_of_dvd (Nat.succ_pos n) e).trans (mem_range.mp hn))

lemma prime_budget {P : Finset ℕ} {Y : ℕ} (hy : 0 < Y) (h : P ⊆ Y.primesLE) :
    (∑ q ∈ P, 2 / (q:ℝ) * log q) ≤ 4 * log Y := by
  have good : Good P := fun q hq => (Nat.mem_primesLE.mp (h hq)).2
  have row := sum_le_sum (fun n hn => logs_per_row P good (Y:=Y) hn)
  rw [sum_comm,sum_const,card_range,nsmul_eq_mul] at row
  have localbound (q : ℕ) (hq : q ∈ P) :
      (Y:ℝ) * (2 / (q:ℝ) * log q) ≤
      4 * ∑ n ∈ range Y, if q ∣ n+1 then log q else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples]
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp (h hq)
    have k : Y ≤ 2*(Y/q)*q := by
      have l : 1 ≤ Y/q := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa)
      nlinarith [Nat.lt_div_mul_add (a:=Y) hp.pos]
    have kr : (Y:ℝ) ≤ 2*((Y/q:ℕ):ℝ)*q := by exact_mod_cast k
    rw [← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg q)
    rw [← mul_div_assoc,div_le_iff₀ (by exact_mod_cast hp.pos : (0:ℝ) < q)]
    linarith
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<Y by exact_mod_cast hy)
  rw [mul_sum]
  apply (sum_le_sum localbound).trans
  rw [← mul_sum]
  linarith

def total (P : Finset ℕ) := ∏ q ∈ P, (1 + rate q)
def budget (P : Finset ℕ) := ∑ q ∈ P, 2 / (q:ℝ) * log q
def moment (P : Finset ℕ) := ∑ S ∈ P.powerset, wt S * log (period S)

lemma total_eq (P : Finset ℕ) : total P = ∑ S ∈ P.powerset, wt S :=
  prod_one_add _

lemma moment_eq {P : Finset ℕ} (hp : ∀ q ∈ P, q.Prime ∧ 5 ≤ q) :
    moment P = total P * budget P := by
  induction P using Finset.induction_on with
  | empty => simp [moment,total,budget,period]
  | @insert q P hq ih =>
    have hs : ∀ j ∈ P, j.Prime ∧ 5 ≤ j := fun j h => hp j (mem_insert_of_mem h)
    have hq' := hp q (mem_insert_self _ _)
    have hstep (S) (hS : S ∈ P.powerset) :
        wt (insert q S) * log (period (insert q S)) =
          rate q * log q * wt S + rate q * (wt S * log (period S)) := by
      have nq : q ∉ S := fun e => hq (mem_powerset.mp hS e)
      have sp := positive (S:=S) (fun j h => (hs j (mem_powerset.mp hS h)).1)
      rw [show wt (insert q S) = rate q * wt S from prod_insert nq,
        show period (insert q S) = q * period S from prod_insert nq,
        Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr hq'.1.ne_zero) (by positivity)]
      ring
    have ratio : (1+rate q)*(2/(q:ℝ)) = rate q := by
      have h : (5:ℝ) ≤ q := by exact_mod_cast hq'.2
      have h1 : 0 < (q:ℝ)-2 := by linarith
      have h2 : (0:ℝ)<q := by linarith
      unfold rate
      field_simp
      ring
    rw [moment,sum_powerset_insert hq,sum_congr (s₁:=P.powerset) (f:=fun S =>
      wt (insert q S) * log (period (insert q S))) rfl hstep,
      sum_add_distrib,← mul_sum,← mul_sum,← total_eq]
    change moment P + (rate q * log q * total P + rate q * moment P) = _
    rw [ih hs,show total (insert q P) = (1+rate q)*total P from prod_insert hq,
      show budget (insert q P) = 2/(q:ℝ)*log q + budget P from sum_insert hq]
    linear_combination -(log q * total P) * ratio

lemma trunc_keeps_half {Y : ℕ} (hy : 1 < Y) {P : Finset ℕ} (hs : P ⊆ Y.primesLE)
    (hp : ∀ q ∈ P, 5 ≤ q) : total P ≤ 2 * mass P (Y^8) := by
  have hp' : ∀ q ∈ P, q.Prime ∧ 5 ≤ q := fun q h => ⟨(Nat.mem_primesLE.mp (hs h)).2,hp q h⟩
  have tn : 0 ≤ total P :=
    prod_nonneg fun q h => add_nonneg zero_le_one (rate_bounds (hp q h)).1.le
  have mom : moment P ≤ total P * (4 * log Y) := by
    rw [moment_eq hp']
    exact mul_le_mul_of_nonneg_left (prime_budget (by omega) hs) tn
  have cover (S) (h : S ∈ P.powerset) :
      wt S * (8 * log Y) ≤ wt S * log (period S) +
      (if period S ≤ Y^8 then wt S else 0) * (8 * log Y) := by
    have nn := wt_nn (S:=S) fun q hh => hp q (mem_powerset.mp h hh)
    split
    · exact le_add_of_nonneg_left (mul_nonneg nn (log_natCast_nonneg _))
    next e =>
      rw [zero_mul,add_zero]
      apply mul_le_mul_of_nonneg_left _ nn
      have a := log_le_log (show 0 < ((Y^8:ℕ):ℝ) by positivity)
        (show ((Y^8:ℕ):ℝ) ≤ period S by exact_mod_cast (not_le.mp e).le)
      simpa [log_pow] using a
  have le := sum_le_sum cover
  rw [sum_add_distrib,← sum_mul,← sum_mul,← sum_filter,← total_eq] at le
  change total P * (8 * log Y) ≤ moment P + mass P (Y^8) * (8 * log Y) at le
  apply le_of_mul_le_mul_right _ (show 0 < log Y from log_pos (by exact_mod_cast hy))
  linarith

def pool (Y p : ℕ) : Finset ℕ := ((Y.primesLE.erase 2).erase 3).erase p

lemma pool_char {Y p q : ℕ} (h : q ∈ pool Y p) :
    q.Prime ∧ 5 ≤ q ∧ q ≤ Y ∧ q ≠ p := by
  simp only [pool,mem_erase,Nat.mem_primesLE] at h
  have k := h.2.2.2.2
  have h2 := k.two_le
  have h4 : q ≠ 4 := fun e => by rw [e] at k; revert k; decide
  exact ⟨k,by omega,by omega,by omega⟩

def euler (q : ℕ) : ℝ := (1 - (q:ℝ)⁻¹)⁻¹

lemma euler_bounds {q : ℕ} (hq : q.Prime) : 0 ≤ euler q ∧ euler q ≤ 2 := by
  have h : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have inv : (q:ℝ)⁻¹ ≤ 1/2 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by simpa using hq.two_le)
  unfold euler
  exact ⟨inv_nonneg.mpr (by linarith), (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)⟩

lemma erase_cost (Y : ℕ) (S : Finset ℕ) (hs : S ⊆ Y.primesLE) (x : ℕ) :
    (∏ q ∈ S, euler q) ≤ 2 * ∏ q ∈ S.erase x, euler q := by
  have nn (q) (hq : q ∈ S) := (euler_bounds (Nat.mem_primesLE.mp (hs hq)).2).1
  by_cases h : x ∈ S
  · exact (mul_prod_erase S euler h).symm.le.trans (mul_le_mul_of_nonneg_right
      (euler_bounds (Nat.mem_primesLE.mp (hs h)).2).2
      (prod_nonneg fun q hq => nn q (mem_of_mem_erase hq)))
  rw [erase_eq_of_notMem h]
  linarith [prod_nonneg nn]

lemma rate_euler {q : ℕ} (h : 5 ≤ q) : (euler q)^2 ≤ 1 + rate q := by
  have a : (5:ℝ) ≤ q := by exact_mod_cast h
  have x : 0 < (q:ℝ) := by linarith
  have y : 0 < (q:ℝ) - 2 := by linarith
  have z : 0 < (q:ℝ) - 1 := by linarith
  unfold euler rate
  rw [show (1:ℝ)-(q:ℝ)⁻¹ = (q-1)/q by field_simp]
  field_simp
  nlinarith

lemma harmonic_wheel (m : ℕ) : log m ≤ ∏ p ∈ m.primesLE, euler p := by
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
  rw [eq] at hL
  exact hL

lemma mass_lower {Y : ℕ} (hy : 1 < Y) (p : ℕ) :
    log Y ^ 2 ≤ 128 * mass (pool Y p) (Y^8) := by
  have h1 : Y.primesLE.erase 2 ⊆ Y.primesLE := erase_subset _ _
  have h2 : (Y.primesLE.erase 2).erase 3 ⊆ Y.primesLE := (erase_subset _ _).trans h1
  have hu : log Y ≤ 8 * ∏ q ∈ pool Y p, euler q := by
    unfold pool
    linarith [harmonic_wheel Y,erase_cost Y _ (Subset.refl Y.primesLE) 2,erase_cost Y _ h1 3,
      erase_cost Y _ h2 p]
  have hl : (∏ q ∈ pool Y p, euler q)^2 ≤ total (pool Y p) := by
    rw [← prod_pow]
    exact prod_le_prod₀ (fun _ _ => sq_nonneg _) fun q h => rate_euler (pool_char h).2.1
  have he := trunc_keeps_half hy (show pool Y p ⊆ Y.primesLE from (erase_subset _ _).trans h2)
    (fun q h => (pool_char h).2.1)
  nlinarith [log_natCast_nonneg Y]

def forbidden (p q : ℕ) := (p * ((q+1)/2)) % q

lemma twice {Y p q : ℕ} (h : q ∈ pool Y p) :
    2 * forbidden p q ≡ p [MOD q] := by
  obtain ⟨hp,hq,_,_⟩ := pool_char h
  have odd := hp.odd_of_ne_two (by omega)
  rw [Nat.odd_iff] at odd
  apply ((Nat.mod_modEq _ q).mul_left 2).trans
  rw [show 2 * (p * ((q+1)/2)) = p*(q+1) by
    rw [← mul_assoc,mul_comm 2, mul_assoc, show 2*((q+1)/2)=q+1 by omega]]
  simp [Nat.ModEq,mul_add]

lemma allowed {Y p q : ℕ} (hp : p.Prime) (h : q ∈ pool Y p) :
    Allowed (forbidden p) q := by
  obtain ⟨hq,h5,_,hne⟩ := pool_char h
  refine ⟨hq,h5,?_,Nat.mod_lt _ hq.pos⟩
  by_contra! hf
  have he := twice h
  rw [show forbidden p q = 0 by omega, mul_zero] at he
  exact hne ((Nat.dvd_prime hp).mp (Nat.modEq_zero_iff_dvd.mp he.symm) |>.resolve_left hq.ne_one)

def pairs (X Y p : ℕ) : Finset ℕ :=
  (X.primesLE \ Y.primesLE).filter (fun n => (2*n-p).Prime)

lemma pairs_mem {X Y p n : ℕ} :
    n ∈ pairs X Y p ↔ Y < n ∧ n ≤ X ∧ n.Prime ∧ (2*n-p).Prime := by
  simp [pairs,Nat.mem_primesLE]
  grind

lemma avoids {X Y p n : ℕ} (hp : p ≤ Y) (hn : n ∈ pairs X Y p)
    (q : ℕ) (hq : q ∈ pool Y p) : n % q ≠ 0 ∧ n % q ≠ forbidden p q := by
  obtain ⟨hy,hx,hn,hb⟩ := pairs_mem.mp hn
  obtain ⟨pr,_,le,_⟩ := pool_char hq
  constructor
  · intro he
    exact pr.ne_one ((Nat.dvd_prime hn).mp (Nat.dvd_of_mod_eq_zero he) |>.resolve_right (by omega))
  · intro he
    have heq : n ≡ forbidden p q [MOD q] := he ▸ Nat.mod_modEq n q |>.symm
    have dv := (Nat.modEq_iff_dvd' (show p ≤ 2*n by omega)).mp
      (((heq.mul_left 2).trans (twice hq)).symm)
    exact pr.ne_one ((Nat.dvd_prime hb).mp dv |>.resolve_right (by omega))

theorem pair_bound {X Y p : ℕ} (hy : 1 < Y) (hy' : 16 ≤ log Y) (hx : Y^32 ≤ X)
    (hp : p.Prime) (hp' : p ≤ Y) :
    ((pairs X Y p).card:ℝ) * log Y ^ 2 ≤ 384 * X := by
  have e := large_sieve (P:=pool Y p) (a:=forbidden p) (fun _ h => allowed hp h)
    (Y^8) (X+1) (pairs X Y p)
    (fun n h => mem_range.mpr (Nat.lt_succ_of_le (pairs_mem.mp h).2.1))
    (fun n h => avoids hp' h)
  let M := mass (pool Y p) (Y^8)
  have hm : log Y ^ 2 ≤ 128*M := mass_lower hy p
  have hm1 : 1 ≤ M := by nlinarith
  have cost : (((Y^8:ℕ):ℝ))^4 ≤ (X:ℝ) := by
    rw [← Nat.cast_pow,← pow_mul]
    exact_mod_cast hx
  have hxp : 1 ≤ (X:ℝ) := by exact_mod_cast le_trans (Nat.one_le_pow 32 Y (by omega)) hx
  have step : ((pairs X Y p).card:ℝ)*M ≤ 3*X := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < M)
    rw [mul_assoc,← sq]
    apply e.trans
    rw [Nat.cast_add,Nat.cast_one]
    change ((X:ℝ)+1)*M + _ ≤ 3*X*M
    nlinarith
  linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) (pairs X Y p).card)]

def survivors (X Y : ℕ) (B : Finset ℕ) :=
  (X.primesLE \ Y.primesLE) \ B.biUnion (pairs X Y)

lemma survivor_rule {X Y : ℕ} {B : Finset ℕ} {n : ℕ}
    (h : n ∈ survivors X Y B) :
    Y < n ∧ n ≤ X ∧ n.Prime ∧ ∀ p ∈ B, ¬ (2*n-p).Prime := by
  obtain ⟨hn,hn'⟩ := mem_sdiff.mp h
  obtain ⟨hx,hy⟩ := mem_sdiff.mp hn
  obtain ⟨le,hp⟩ := Nat.mem_primesLE.mp hx
  have gt : Y < n := lt_of_not_ge fun he => hy (Nat.mem_primesLE.mpr ⟨he,hp⟩)
  exact ⟨gt,le,hp,fun p hb he => hn' (mem_biUnion.mpr ⟨p,hb,pairs_mem.mpr ⟨gt,le,hp,he⟩⟩)⟩

lemma bad_bound {X Y : ℕ} {B : Finset ℕ} (hy : 1 < Y) (hy' : 16 ≤ log Y)
    (hx : Y^32 ≤ X) (hs : B ⊆ Y.primesLE) :
    ((B.biUnion (pairs X Y)).card:ℝ) * log Y ^ 2 ≤ B.card * (384 * (X:ℝ)) := by
  have eq (p) (hp : p ∈ B) :=
    pair_bound hy hy' hx (Nat.mem_primesLE.mp (hs hp)).2 (Nat.mem_primesLE.mp (hs hp)).1
  have h := sum_le_sum eq
  rw [← sum_mul,sum_const,nsmul_eq_mul] at h
  apply le_trans _ h
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_biUnion_le) (sq_nonneg _)

lemma many_primes {Y : ℕ} (hy : 4 ≤ Y) :
    (2:ℝ)/100 * ((Y^32:ℕ):ℝ) ≤ ((Y^32).primesLE.card:ℝ) * log Y := by
  have ly : 0 < log Y := log_pos (by exact_mod_cast (show 1 < Y by omega))
  have yp := Nat.le_self_pow (show 32 ≠ 0 by decide) Y
  have h := Chebyshev.pi_ge_of_four_le (hy.trans yp)
  rw [← Nat.primesLE_card_eq_primeCounting] at h
  have e : log ((Y^32:ℕ):ℝ) = 32 * log Y := by rw [Nat.cast_pow,log_pow];norm_num
  rw [e,div_le_iff₀ (by positivity)] at h
  linarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (Y^32))]

lemma few_small {Y : ℕ} (hy : 64 ≤ Y) :
    (Y.primesLE.card:ℝ) * log Y ≤ ((Y^32:ℕ):ℝ) / 4096 := by
  have hl : Y.primesLE.card ≤ Y := by
    rw [Nat.primesLE_eq_filter_Icc_one]
    exact (card_filter_le _ _).trans (by simp)
  have le : 4096 * Y^2 ≤ Y^32 := by
    have h1 : 4096 ≤ Y^2 := by nlinarith
    have h2 := Nat.mul_le_mul_right (Y^2) h1
    rw [← pow_add] at h2
    exact h2.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have ee : (4096:ℝ) * (Y:ℝ)^2 ≤ ((Y^32:ℕ):ℝ) := by exact_mod_cast le
  have up := mul_le_mul (show (Y.primesLE.card:ℝ) ≤ Y by exact_mod_cast hl)
    (log_le_self (Nat.cast_nonneg Y)) (log_natCast_nonneg Y) (Nat.cast_nonneg Y)
  linarith

theorem many_survivors {Y : ℕ} (hy : 64 ≤ Y) (hy' : 16 ≤ log Y)
    {B : Finset ℕ} (hs : B ⊆ Y.primesLE) (hb : (B.card:ℝ) ≤ log Y / 32768) :
    ((Y^32:ℕ):ℝ) / 128 ≤ ((survivors (Y^32) Y B).card:ℝ) * log Y := by
  let X := Y^32
  let A := X.primesLE \ Y.primesLE
  let E := B.biUnion (pairs X Y)
  have h1 : X.primesLE.card ≤ A.card + Y.primesLE.card := card_le_card_sdiff_add_card
  have h2 : A.card ≤ (survivors X Y B).card + E.card := card_le_card_sdiff_add_card
  have h : (X.primesLE.card:ℝ) ≤ (survivors X Y B).card + (E.card:ℝ) + Y.primesLE.card := by
    exact_mod_cast (show X.primesLE.card ≤ (survivors X Y B).card + E.card + Y.primesLE.card by omega)
  have bad : (E.card:ℝ) * log Y ≤ (384:ℝ)*X/32768 := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < log Y)
    rw [mul_assoc,← sq]
    apply (bad_bound (X:=X) (by omega) hy' le_rfl hs).trans
    linarith [mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ 384*X by positivity)]
  have le : (2:ℝ)/100 * X ≤ (X.primesLE.card:ℝ) * log Y := many_primes (by omega)
  have le' : (Y.primesLE.card:ℝ) * log Y ≤ (X:ℝ) / 4096 := few_small hy
  change (X:ℝ)/128 ≤ ((survivors X Y B).card:ℝ) * log Y
  linarith [mul_le_mul_of_nonneg_right h (log_natCast_nonneg Y),Nat.cast_nonneg (α:=ℝ) X]

def cutoff (Y : ℕ) := log Y * log (log Y) / 131072
def bank (Y : ℕ) := (⌊cutoff Y⌋₊).primesLE

lemma bank_bound :
    ∀ᶠ Y : ℕ in atTop, bank Y ⊆ Y.primesLE ∧ ((bank Y).card:ℝ) ≤ log Y / 32768 := by
  have l : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ll : Tendsto (fun Y : ℕ => log (log Y)) atTop atTop := tendsto_log_atTop.comp l
  have t : Tendsto cutoff atTop atTop :=
    (l.atTop_mul_atTop₀ ll).atTop_div_const (by norm_num : (0:ℝ) < 131072)
  have lim : ∀ᶠ x : ℝ in atTop, log x ≤ sqrt x := by
    filter_upwards [(isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).bound
      (show (0:ℝ)<1 by norm_num), eventually_ge_atTop 1] with x hx hx'
    simpa only [Real.norm_of_nonneg (log_nonneg hx'),Real.norm_of_nonneg
      (sqrt_nonneg x),← sqrt_eq_rpow,one_mul] using hx
  filter_upwards [l.eventually (eventually_ge_atTop 1),ll.eventually (eventually_ge_atTop 32),
    t.eventually (Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1/2 by norm_num)),
    tendsto_natCast_atTop_atTop.eventually lim] with Y hy hl hp hsq
  have c : 0 ≤ cutoff Y := by
    unfold cutoff
    have : 0 ≤ log (log Y) := by linarith
    have := log_natCast_nonneg Y
    positivity
  constructor
  · apply Nat.primesLE_mono
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply (Nat.floor_le c).trans
    have l0 := log_natCast_nonneg Y
    unfold cutoff
    nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) Y),log_le_self l0]
  have lc : log (log Y)/2 ≤ log (cutoff Y) := by
    have l1 : log Y > 0 := by linarith
    have l2 : log (log Y) > 0 := by linarith
    rw [cutoff,log_div (by positivity) (by norm_num), log_mul l1.ne' l2.ne',
      show (131072:ℝ)=2^17 by norm_num, log_pow]
    push_cast
    linarith [log_two_lt_d9,log_nonneg (by linarith : 1 ≤ log (log Y))]
  have hf : log 4 ≤ (3:ℝ)/2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    push_cast
    linarith [log_two_lt_d9]
  rw [bank,Nat.primesLE_card_eq_primeCounting]
  apply hp.trans
  rw [div_le_iff₀ (by linarith : 0 < log (cutoff Y))]
  linarith [mul_le_mul_of_nonneg_right hf c,
    mul_le_mul_of_nonneg_left lc (log_natCast_nonneg Y),
    show 131072 * cutoff Y = log Y * log (log Y) by unfold cutoff; ring]

def Hard (n : ℕ) : Prop :=
  n.Prime ∧ ∀ p r : ℕ, p.Prime → r.Prime → p+r = 2*n →
    log ((2*n:ℕ):ℝ) * log (log ((2*n:ℕ):ℝ)) / 16777216 < (p:ℝ)

theorem hard_prime_centers :
    ∀ᶠ Y : ℕ in atTop, ∃ A : Finset ℕ,
      ((Y^32:ℕ):ℝ) ≤ 128 * A.card * log Y ∧
      ∀ n ∈ A, Y < n ∧ n ≤ Y^32 ∧ Hard n := by
  have l : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 64,l.eventually (eventually_ge_atTop 64),
    bank_bound] with Y hy hl hb
  let A := survivors (Y^32) Y (bank Y)
  refine ⟨A,?_,?_⟩
  · linarith [many_survivors hy (by linarith) hb.1 hb.2]
  intro n hn
  obtain ⟨gt,le,hp,ha⟩ := survivor_rule hn
  refine ⟨gt,le,hp,?_⟩
  intro p r pp pr ep
  have cut : cutoff Y < (p:ℝ) := by
    by_contra! lep
    exact ha p (Nat.mem_primesLE.mpr ⟨Nat.le_floor lep,pp⟩) (by rwa [← ep,Nat.add_sub_cancel_left])
  let x := ((2*n:ℕ):ℝ)
  have xp : 1 < x := by unfold x; exact_mod_cast (show 1 < 2*n by omega)
  have lu : log x ≤ 33*log Y := by
    have h := log_le_log (by linarith : 0 < x)
      (show x ≤ 2*(Y:ℝ)^32 by unfold x; exact_mod_cast Nat.mul_le_mul_left 2 le)
    rw [log_mul (by norm_num) (by positivity),log_pow] at h
    push_cast at h
    linarith [log_two_lt_d9]
  have l2 : log (log x) ≤ 2*log (log Y) := by
    have h := log_le_log (log_pos xp) (show log x ≤ log Y ^ 2 by nlinarith)
    rwa [log_pow,Nat.cast_ofNat] at h
  have nn : 0 ≤ log (log Y) := log_nonneg (by linarith)
  apply lt_of_le_of_lt _ cut
  change log x * log (log x)/16777216 ≤ log Y * log (log Y)/131072
  linarith [mul_le_mul_of_nonneg_right lu nn,
    mul_le_mul_of_nonneg_left l2 (log_pos xp).le,
    mul_nonneg (log_natCast_nonneg Y) nn]

theorem unbounded_hard (M : ℕ) :
    ∃ N : ℕ, M < N ∧ Even N ∧ (∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p+r = N) ∧
      ∀ p r : ℕ, p.Prime → r.Prime → p+r = N →
        log N * log (log N) / 16777216 < (p:ℝ) := by
  obtain ⟨Y,⟨A,ha,hA⟩,hy⟩ := (hard_prime_centers.and (eventually_gt_atTop M)).exists
  have h : A.Nonempty := by
    by_contra! he
    rw [he,card_empty,Nat.cast_zero,mul_zero,zero_mul] at ha
    have : 0 < Y := by omega
    exact (not_le_of_gt (by positivity)) ha
  obtain ⟨n,hn⟩ := h
  obtain ⟨gt,_,hp,hp'⟩ := hA n hn
  exact ⟨2*n,by omega,⟨n,by omega⟩,⟨n,n,hp,hp,by omega⟩,hp'⟩

end PrimePairSieve
end
#print axioms PrimePairSieve.large_sieve
#print axioms PrimePairSieve.pair_bound
#print axioms PrimePairSieve.many_survivors
#print axioms PrimePairSieve.hard_prime_centers
#print axioms PrimePairSieve.unbounded_hard
