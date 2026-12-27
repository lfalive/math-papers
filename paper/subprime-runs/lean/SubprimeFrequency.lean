import SubprimePotential
namespace SubprimeIndependent

def charge (x : ℕ × ℕ) : ℕ := mixedCount x
def credit (x : ℕ × ℕ) : ℕ := if mixedCount x=0 then 1 else 0
def rate : ℚ := 42/25

lemma mixedCount_le (x : ℕ × ℕ) : mixedCount x ≤ 2 := by
  unfold mixedCount
  split <;> split <;> omega

theorem mixed_run_rate (x : ℕ × ℕ) (k : ℕ) (hst : x.1 ≤ 2*x.2)
    (hk : 1 ≤ k) (h1 : 1 < x.1+x.2) (ho1 : (x.1+x.2)%2=1)
    (h2 : 1 < x.2+subprimeValue (x.1+x.2)) (ho2 : (x.2+subprimeValue (x.1+x.2))%2=1) :
    (W (mixedRun x k):ℚ)*rate^(credit x) ≤ (W x:ℚ)*rate^(charge x) := by
  obtain ⟨s,t⟩ := x
  have h := mixed_run_weight_bounds s t k hst hk h1 ho1 h2 ho2
  let x := (s,t)
  let y := mixedRun x k
  change (_ → 5*W y ≤ 14*W x) ∧ (_ → 2*W y ≤ 3*W x) ∧ (_ → 200*W y ≤ 119*W x) at h
  change (W y:ℚ)*rate^(credit x) ≤ (W x:ℚ)*rate^(charge x)
  have hm := mixedCount_le x
  have hx : 0 ≤ (W x:ℚ) := by positivity
  have hy : 0 ≤ (W y:ℚ) := by positivity
  have hcases : mixedCount x=0 ∨ mixedCount x=1 ∨ mixedCount x=2 := by omega
  rcases hcases with h0|h1|h2
  · have hh : 200*(W y:ℚ) ≤ 119*(W x:ℚ) := by exact_mod_cast h.2.2 h0
    norm_num [charge,credit,h0,rate]
    linarith
  · have hh : 2*(W y:ℚ) ≤ 3*(W x:ℚ) := by exact_mod_cast h.2.1 h1
    norm_num [charge,credit,h1,rate]
    linarith
  · have hh : 5*(W y:ℚ) ≤ 14*(W x:ℚ) := by exact_mod_cast h.1 h2
    norm_num [charge,credit,h2,rate]
    linarith

def charges (xs : ℕ → ℕ × ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => charges xs n+charge (xs n)
def credits (xs : ℕ → ℕ × ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => credits xs n+credit (xs n)

theorem accumulated_potential (xs : ℕ → ℕ × ℕ)
    (h : ∀ n,(W (xs (n+1)):ℚ)*rate^(credit (xs n)) ≤ (W (xs n):ℚ)*rate^(charge (xs n))) :
    ∀ n,(W (xs n):ℚ)*rate^(credits xs n) ≤ (W (xs 0):ℚ)*rate^(charges xs n) := by
  have hp : 0 < rate := by norm_num [rate]
  intro n
  induction n with
  | zero => simp [charges,credits]
  | succ n ih =>
    rw [credits,charges,pow_add,pow_add]
    calc
      _ = ((W (xs (n+1)):ℚ)*rate^(credit (xs n)))*rate^(credits xs n) := by ring
      _ ≤ ((W (xs n):ℚ)*rate^(charge (xs n)))*rate^(credits xs n) :=
        mul_le_mul_of_nonneg_right (h n) (by positivity)
      _ = ((W (xs n):ℚ)*rate^(credits xs n))*rate^(charge (xs n)) := by ring
      _ ≤ ((W (xs 0):ℚ)*rate^(charges xs n))*rate^(charge (xs n)) :=
        mul_le_mul_of_nonneg_right ih (by positivity)
      _ = _ := by ring

theorem bounded_of_frequency (xs : ℕ → ℕ × ℕ)
    (h : ∀ n,(W (xs (n+1)):ℚ)*rate^(credit (xs n)) ≤ (W (xs n):ℚ)*rate^(charge (xs n)))
    (K : ℕ) (hfreq : ∀ n,charges xs n ≤ credits xs n+K) :
    ∀ n,(W (xs n):ℚ) ≤ (W (xs 0):ℚ)*rate^K := by
  intro n
  have hp : 0 < rate := by norm_num [rate]
  have hpow : rate^(charges xs n) ≤ rate^(credits xs n+K) :=
    pow_le_pow_right₀ (by norm_num [rate]) (hfreq n)
  have h1 := accumulated_potential xs h n
  have h2 := mul_le_mul_of_nonneg_left hpow (show 0 ≤ (W (xs 0):ℚ) by positivity)
  rw [pow_add] at h2
  have h3 := h1.trans h2
  have he : (W (xs 0):ℚ)*(rate^(credits xs n)*rate^K) =
      ((W (xs 0):ℚ)*rate^K)*rate^(credits xs n) := by ring
  rw [he] at h3
  exact le_of_mul_le_mul_right h3 (pow_pos hp _)

lemma step_even_eq_avg (x : ℕ × ℕ) (he : (x.1+x.2)%2=0) (hbig : 2 < x.1+x.2) :
    step x=avg x := by
  have hn : ¬(x.1+x.2).Prime := by
    intro hp
    rcases hp.eq_two_or_odd with h|h <;> omega
  have hm := (Nat.minFac_eq_two_iff (x.1+x.2)).mpr (by omega)
  simp [step,avg,subprimeValue,hn,hm]

lemma avg_actual (x : ℕ × ℕ) (k : ℕ)
    (h : ∀ j, j < k → (((step^[j]) x).1+((step^[j]) x).2)%2=0 ∧
      2 < ((step^[j]) x).1+((step^[j]) x).2) :
    (step^[k]) x=(avg^[k]) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he := h k (by omega)
    have hh := step_even_eq_avg _ he.1 he.2
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hh]
    rw [ih (fun j hj=>h j (by omega))]

/-- Actual run-end samples. Each mixed transition is followed by k>=1
actual averaging steps, justified by an even sum larger than two. No
probabilistic model or periodicity assumption is part of this contract. -/
def samples (start : ℕ × ℕ) (time : ℕ → ℕ) (n : ℕ) : ℕ × ℕ :=
  (step^[time n]) start

theorem actual_sample_run (start : ℕ × ℕ) (time k : ℕ → ℕ)
    (ht : ∀ n,time (n+1)=k n+2+time n)
    (havg : ∀ n j, j < k n →
       let x := (step^[j]) (step (step (samples start time n)))
       (x.1+x.2)%2=0 ∧ 2 < x.1+x.2) :
    ∀ n, samples start time (n+1)=mixedRun (samples start time n) (k n) := by
  intro n
  unfold samples mixedRun
  rw [ht n,Function.iterate_add_apply,Function.iterate_add_apply]
  change (step^[k n]) (step (step ((step^[time n]) start))) =
      (avg^[k n]) (step (step ((step^[time n]) start)))
  exact avg_actual _ _ (havg n)

def PairEventuallyPeriodic (start : ℕ × ℕ) : Prop :=
  ∃ i p : ℕ,0 < p ∧ ∀ n,(step^[i+n+p]) start=(step^[i+n]) start

theorem bounded_samples_periodic (start : ℕ × ℕ) (time : ℕ → ℕ)
    (ht : StrictMono time) (M : ℚ) (hM : ∀ n,(W (samples start time n):ℚ) ≤ M) :
    PairEventuallyPeriodic start := by
  obtain ⟨B,hB⟩ := exists_nat_gt M
  have hb (n : ℕ) : W (samples start time n) < B := by
    exact_mod_cast (hM n).trans_lt hB
  let f : ℕ → Fin B × Fin B := fun n=>
    (⟨(samples start time n).1,by have := hb n; unfold W at this; omega⟩,
     ⟨(samples start time n).2,by have := hb n; unfold W at this; omega⟩)
  obtain ⟨a,b,hab,heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have he : samples start time a=samples start time b := by
    apply Prod.ext
    · exact congrArg (fun z:Fin B × Fin B=>z.1.val) heq
    · exact congrArg (fun z:Fin B × Fin B=>z.2.val) heq
  have hr : ∃ i j, i < j ∧ (step^[i]) start=(step^[j]) start := by
    rcases lt_or_gt_of_ne hab with hh|hh
    · exact ⟨time a,time b,ht hh,he⟩
    · exact ⟨time b,time a,ht hh,he.symm⟩
  obtain ⟨i,j,hij,hrep⟩ := hr
  refine ⟨i,j-i,by omega,?_⟩
  intro n
  rw [show i+n+(j-i)=n+j by omega,show i+n=n+i by omega,
    Function.iterate_add_apply,Function.iterate_add_apply,hrep]

/-- Deterministic frequency sufficient condition along actual subprime-Fibonacci
runs: total count of both-composite transitions may lag twice both-prime plus
single-prime transitions by at most fixed K, with no restriction on ordering. -/
theorem actual_frequency_periodic (start : ℕ × ℕ) (time k : ℕ → ℕ)
    (ht : ∀ n,time (n+1)=k n+2+time n) (hk : ∀ n,1 ≤ k n)
    (havg : ∀ n j, j < k n →
       let x := (step^[j]) (step (step (samples start time n)))
       (x.1+x.2)%2=0 ∧ 2 < x.1+x.2)
    (hcone : ∀ n, (samples start time n).1 ≤ 2*(samples start time n).2)
    (hmix : ∀ n, let x := samples start time n
      1 < x.1+x.2 ∧ (x.1+x.2)%2=1 ∧
      1 < x.2+subprimeValue (x.1+x.2) ∧ (x.2+subprimeValue (x.1+x.2))%2=1)
    (K : ℕ) (hfreq : ∀ n,charges (samples start time) n ≤ credits (samples start time) n+K) :
    PairEventuallyPeriodic start := by
  apply bounded_samples_periodic start time
    (strictMono_nat_of_lt_succ (by intro n; rw [ht n]; omega))
    ((W (samples start time 0):ℚ)*rate^K)
  apply bounded_of_frequency (samples start time) _ K hfreq
  intro n
  rw [actual_sample_run start time k ht havg n]
  exact mixed_run_rate _ _ (hcone n) (hk n) (hmix n).1 (hmix n).2.1 (hmix n).2.2.1 (hmix n).2.2.2

#print axioms mixed_run_rate
#print axioms accumulated_potential
#print axioms bounded_of_frequency
#print axioms actual_sample_run
#print axioms actual_frequency_periodic
end SubprimeIndependent
