import PrimePairSieve

/- Adapt the finite tensor sieve of Minimum/PrimePairSieve.lean
   to three arbitrary forbidden residues at each prime. -/
open Finset Filter Real PrimePairSieve
noncomputable section
namespace ShiftBatch.Triple

def rate (q : ℕ) : ℝ := 3 / ((q:ℝ) - 3)
def wt (S : Finset ℕ) : ℝ := ∏ q ∈ S, rate q
def test (a : ℕ → Finset ℕ) (q i : ℕ) : ℝ :=
  if i ∈ a q then -1 else rate q

def Allowed (a : ℕ → Finset ℕ) (q : ℕ) :=
  q.Prime ∧ 7 ≤ q ∧ a q ⊆ range q ∧ (a q).card = 3

lemma rate_bounds {q : ℕ} (h : 7 ≤ q) : 0 < rate q ∧ rate q ≤ 1 := by
  have h' : (7:ℝ) ≤ q := by exact_mod_cast h
  unfold rate
  constructor
  · exact div_pos (by norm_num) (by linarith)
  · exact (div_le_iff₀ (by linarith : 0 < (q:ℝ)-3)).mpr (by linarith)

lemma test_values {q : ℕ} {a : ℕ → Finset ℕ} (h : Allowed a q) (F : ℝ → ℝ) :
    (∑ i ∈ range q, F (test a q i)) = 3*F (-1) + ((q:ℝ)-3)*F (rate q) := by
  have hc : ((range q).filter fun i => i ∈ a q).card = 3 := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr h.2.2.1, h.2.2.2]
  have hd : (((range q).filter fun i => i ∉ a q).card:ℝ) = q - 3 := by
    have t := card_filter_add_card_filter_not (s:=range q) (fun i => i ∈ a q)
    rw [hc,card_range] at t
    exact eq_sub_of_add_eq' (by exact_mod_cast t)
  unfold test
  simp_rw [apply_ite F]
  rw [sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hc,hd,Nat.cast_ofNat]

lemma test_zero {q : ℕ} {a : ℕ → Finset ℕ} (h : Allowed a q) :
    (∑ i ∈ range q, test a q i) = 0 := by
  have e := test_values h id
  simp only [id] at e
  rw [e,rate]
  have hp : (7:ℝ) ≤ q := by exact_mod_cast h.2.1
  rw [mul_div_cancel₀ _ (by linarith)]
  norm_num

lemma test_sq {q : ℕ} {a : ℕ → Finset ℕ} (h : Allowed a q) :
    (∑ i ∈ range q, test a q i * test a q i) = q * rate q := by
  rw [test_values h (fun x => x*x)]
  have hp : (7:ℝ) ≤ q := by exact_mod_cast h.2.1
  have eq : ((q:ℝ)-3)*rate q = 3 := mul_div_cancel₀ _ (by linarith)
  rw [← mul_assoc ((q:ℝ)-3), eq]
  linarith

lemma tens_bound {S : Finset ℕ} {a : ℕ → Finset ℕ} (h : ∀ q ∈ S, Allowed a q) (n : ℕ) :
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

lemma wt_nn {S : Finset ℕ} (h : ∀ q ∈ S, 7 ≤ q) : 0 ≤ wt S :=
  prod_nonneg fun q hq => (rate_bounds (h q hq)).1.le

def tensorPair (a : ℕ → Finset ℕ) (S T : Finset ℕ) (q i : ℕ) :=
  (if q ∈ S then test a q i else 1) * (if q ∈ T then test a q i else 1)

lemma pair_eq (S T : Finset ℕ) (a : ℕ → Finset ℕ) (n : ℕ) :
    tens (S ∪ T) (tensorPair a S T) n = tens S (test a) n * tens T (test a) n := by
  simp only [tens,tensorPair,prod_mul_distrib,prod_ite_mem,
    inter_eq_right.mpr (show S ⊆ S ∪ T from subset_union_left),
    inter_eq_right.mpr (show T ⊆ S ∪ T from subset_union_right)]

lemma covariance {a : ℕ → Finset ℕ} {S T : Finset ℕ} (h : ∀ q ∈ S ∪ T, Allowed a q) :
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

lemma pair_sum {a : ℕ → Finset ℕ} {S T : Finset ℕ} (h : ∀ q ∈ S ∪ T, Allowed a q)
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
def mass (P : Finset ℕ) (D : ℕ) := ∑ S ∈ trunc P D, wt S
lemma large_sieve {P : Finset ℕ} {a : ℕ → Finset ℕ} (h : ∀ q ∈ P, Allowed a q)
    (D X : ℕ) (A : Finset ℕ) (ha : A ⊆ range X)
    (avoid : ∀ n ∈ A, ∀ q ∈ P, n % q ∉ a q) :
    (A.card:ℝ) * (mass P D)^2 ≤ X * mass P D + (D:ℝ)^4 := by
  let F := fun n => ∑ S ∈ trunc P D, tens S (test a) n
  have he (n) (hn : n ∈ A) : F n = mass P D := by
    apply sum_congr rfl
    intro S hs
    apply prod_congr rfl
    intro q hq
    simp [test,avoid n hn q (trunc_sub hs hq)]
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

def total (P : Finset ℕ) := ∏ q ∈ P, (1 + rate q)
def budget (P : Finset ℕ) := ∑ q ∈ P, 3 / (q:ℝ) * log q
def moment (P : Finset ℕ) := ∑ S ∈ P.powerset, wt S * log (period S)

lemma total_eq (P : Finset ℕ) : total P = ∑ S ∈ P.powerset, wt S :=
  prod_one_add _

lemma moment_eq {P : Finset ℕ} (hp : ∀ q ∈ P, q.Prime ∧ 7 ≤ q) :
    moment P = total P * budget P := by
  induction P using Finset.induction_on with
  | empty => simp [moment,total,budget,period]
  | @insert q P hq ih =>
    have hs : ∀ j ∈ P, j.Prime ∧ 7 ≤ j := fun j h => hp j (mem_insert_of_mem h)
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
    have ratio : (1+rate q)*(3/(q:ℝ)) = rate q := by
      have h : (7:ℝ) ≤ q := by exact_mod_cast hq'.2
      have h1 : 0 < (q:ℝ)-3 := by linarith
      have h2 : (0:ℝ)<q := by linarith
      unfold rate
      field_simp
      ring
    rw [moment,sum_powerset_insert hq,sum_congr (s₁:=P.powerset) (f:=fun S =>
      wt (insert q S) * log (period (insert q S))) rfl hstep,
      sum_add_distrib,← mul_sum,← mul_sum,← total_eq]
    change moment P + (rate q * log q * total P + rate q * moment P) = _
    rw [ih hs,show total (insert q P) = (1+rate q)*total P from prod_insert hq,
      show budget (insert q P) = 3/(q:ℝ)*log q + budget P from sum_insert hq]
    linear_combination -(log q * total P) * ratio

lemma trunc_keeps_half {Y : ℕ} (hy : 1 < Y) {P : Finset ℕ} (hs : P ⊆ Y.primesLE)
    (hp : ∀ q ∈ P, 7 ≤ q) : total P ≤ 2 * mass P (Y^12) := by
  have hp' : ∀ q ∈ P, q.Prime ∧ 7 ≤ q := fun q h => ⟨(Nat.mem_primesLE.mp (hs h)).2,hp q h⟩
  have tn : 0 ≤ total P :=
    prod_nonneg fun q h => add_nonneg zero_le_one (rate_bounds (hp q h)).1.le
  have mom : moment P ≤ total P * (6 * log Y) := by
    rw [moment_eq hp']
    apply mul_le_mul_of_nonneg_left _ tn
    have h := prime_budget (by omega) hs
    unfold budget
    have e : (∑ q ∈ P, 3/(q:ℝ)*log q) = 3/2 * ∑ q ∈ P, 2/(q:ℝ)*log q := by
      rw [mul_sum]
      exact sum_congr rfl fun q _ => by ring
    rw [e]
    linarith
  have cover (S) (h : S ∈ P.powerset) :
      wt S * (12 * log Y) ≤ wt S * log (period S) +
      (if period S ≤ Y^12 then wt S else 0) * (12 * log Y) := by
    have nn := wt_nn (S:=S) fun q hh => hp q (mem_powerset.mp h hh)
    split
    · exact le_add_of_nonneg_left (mul_nonneg nn (log_natCast_nonneg _))
    next e =>
      rw [zero_mul,add_zero]
      apply mul_le_mul_of_nonneg_left _ nn
      have a := log_le_log (show 0 < ((Y^12:ℕ):ℝ) by positivity)
        (show ((Y^12:ℕ):ℝ) ≤ period S by exact_mod_cast (not_le.mp e).le)
      simpa [log_pow] using a
  have le := sum_le_sum cover
  rw [sum_add_distrib,← sum_mul,← sum_mul,← sum_filter,← total_eq] at le
  change total P * (12 * log Y) ≤ moment P + mass P (Y^12) * (12 * log Y) at le
  apply le_of_mul_le_mul_right _ (show 0 < log Y from log_pos (by exact_mod_cast hy))
  linarith

end ShiftBatch.Triple
