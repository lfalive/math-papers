import SubprimeFrequency
namespace SubprimeIndependent
set_option maxHeartbeats 1800000

def state (start : ℕ × ℕ) (n : ℕ) : ℕ × ℕ := (step^[n]) start

lemma state_succ (start : ℕ × ℕ) (n : ℕ) :
    state start (n+1)=step (state start n) := by simp [state,Function.iterate_succ_apply']

lemma state_add (start : ℕ × ℕ) (n k : ℕ) :
    state start (n+k)=(step^[k]) (state start n) := by
  rw [show n+k=k+n by omega, state, Function.iterate_add_apply]; rfl

lemma repeat_periodic (start : ℕ × ℕ) (i j : ℕ) (hij : i<j)
    (he : state start i=state start j) : PairEventuallyPeriodic start := by
  refine ⟨i,j-i,by omega,?_⟩
  intro n
  change state start (i+n+(j-i))=state start (i+n)
  rw [show i+n+(j-i)=j+n by omega,state_add,state_add,he]

lemma nonperiodic_state_injective (start : ℕ × ℕ) (hn : ¬ PairEventuallyPeriodic start) :
    Function.Injective (state start) := by
  intro i j h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hi|hj
  · exact hn (repeat_periodic start i j hi h)
  · exact hn (repeat_periodic start j i hj h.symm)

lemma subprimeValue_positive (n : ℕ) (hn : 1<n) : 0<subprimeValue n := by
  unfold subprimeValue
  split
  · omega
  · exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.minFac_dvd n)) (Nat.minFac_prime (by omega : n≠1)).pos

lemma subprimeValue_odd (n : ℕ) (ho : n%2=1) : subprimeValue n%2=1 := by
  unfold subprimeValue
  split
  · exact ho
  · have h := Nat.div_mul_cancel (Nat.minFac_dvd n)
    have h' := congrArg (fun v:ℕ=>v%2) h
    rw [Nat.mul_mod,ho] at h'
    by_contra! hh
    have he : (n/n.minFac)%2=0 := by omega
    simp [he] at h'

lemma state_positive (start : ℕ × ℕ) (hs : 0<start.1) (ht : 0<start.2) (n : ℕ) :
    0<(state start n).1 ∧ 0<(state start n).2 := by
  induction n with
  | zero => exact ⟨hs,ht⟩
  | succ n ih =>
    rw [state_succ]
    exact ⟨ih.2,subprimeValue_positive _ (by omega)⟩

lemma nonperiodic_eventual_large_sum (start : ℕ × ℕ) (hs : 0<start.1) (ht : 0<start.2)
    (hn : ¬PairEventuallyPeriodic start) : ∃ M : ℕ,∀ n, M≤n →
      2<(state start n).1+(state start n).2 := by
  have hinj:=nonperiodic_state_injective start hn
  by_cases h : ∃ n,state start n=(1,1)
  · obtain ⟨k,hk⟩:=h
    refine ⟨k+1,?_⟩
    intro n hkn
    have hp := state_positive start hs ht n
    by_contra! hbad
    have he : state start n=(1,1) := Prod.ext (by simp; omega) (by simp; omega)
    have := hinj (he.trans hk.symm)
    omega
  · refine ⟨0,?_⟩
    intro n _
    have hp := state_positive start hs ht n
    by_contra! hh
    exact h ⟨n,Prod.ext (by simp; omega) (by simp; omega)⟩

lemma future_odd_sum (start : ℕ × ℕ) (hn : ¬PairEventuallyPeriodic start)
    (M : ℕ) (hbig : ∀ n,M≤n→2<(state start n).1+(state start n).2)
    (t : ℕ) (ht : M≤t) :
    ∃ k : ℕ, ((state start (t+k)).1+(state start (t+k)).2)%2=1 := by
  by_contra! h
  let B := max (state start t).1 (state start t).2
  have heven (k : ℕ) : ((state start (t+k)).1+(state start (t+k)).2)%2=0 := by
    have := h k
    omega
  have hsBound (k : ℕ) : (state start (t+k)).1≤B ∧ (state start (t+k)).2≤B := by
    induction k with
    | zero => exact ⟨le_max_left _ _,le_max_right _ _⟩
    | succ k ih =>
      rw [show t+(k+1)=t+k+1 by omega,state_succ,step_even_eq_avg _ (heven k) (hbig _ (by omega))]
      change (state start (t+k)).2≤B ∧
        ((state start (t+k)).1+(state start (t+k)).2)/2≤B
      exact ⟨ih.2,by omega⟩
  apply hn
  apply bounded_samples_periodic start (fun n=>t+n) (by intro a b hab; change t+a<t+b; omega) ((51*B:ℕ):ℚ)
  intro n
  have hh:=hsBound n
  change (W (state start (t+n)):ℚ)≤((51*B:ℕ):ℚ)
  exact_mod_cast (show W (state start (t+n))≤51*B from by unfold W; omega)

def OddEven (x : ℕ × ℕ) : Prop := x.1%2=1 ∧ x.2%2=0
def BothOdd (x : ℕ × ℕ) : Prop := x.1%2=1 ∧ x.2%2=1

lemma odd_even_mixed (x : ℕ × ℕ) (h : OddEven x) :
    (x.1+x.2)%2=1 ∧ (x.2+subprimeValue (x.1+x.2))%2=1 ∧ BothOdd (step (step x)) := by
  have h1 : (x.1+x.2)%2=1 := by unfold OddEven at h; omega
  have h2 := subprimeValue_odd _ h1
  have h3 : (x.2+subprimeValue (x.1+x.2))%2=1 := by unfold OddEven at h; omega
  have h4 := subprimeValue_odd _ h3
  exact ⟨h1,h3,⟨h2,h4⟩⟩

lemma odd_even_state_cone (start : ℕ × ℕ) (M : ℕ)
    (hbig : ∀ n,M≤n→2<(state start n).1+(state start n).2)
    (t : ℕ) (ht : M<t) (ho : OddEven (state start t)) :
    (state start t).1≤2*(state start t).2 := by
  obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
  subst t
  have hsum := hbig k (by omega)
  have he : ((state start k).1+(state start k).2)%2=0 := by
    by_contra! hh
    have ho' : ((state start k).1+(state start k).2)%2=1 := by omega
    have hp := subprimeValue_odd _ ho'
    rw [state_succ] at ho
    exact (by unfold OddEven step at ho; omega)
  rw [state_succ,step_even_eq_avg _ he hsum]
  change (state start k).2≤2*(((state start k).1+(state start k).2)/2)
  omega

/-- Following a both-odd state, the first subsequent odd sum comes from an
odd-even exit. Every intermediate step is a genuine average. -/
lemma both_odd_exit (start : ℕ × ℕ) (hn : ¬PairEventuallyPeriodic start)
    (M : ℕ) (hbig : ∀ n,M≤n→2<(state start n).1+(state start n).2)
    (t : ℕ) (ht : M≤t) (ho : BothOdd (state start t)) :
    ∃ k : ℕ, 1≤k ∧ OddEven (state start (t+k)) ∧
      (∀ j, j<k → ((state start (t+j)).1+(state start (t+j)).2)%2=0) := by
  classical
  have hex:=future_odd_sum start hn M hbig t ht
  let k:=Nat.find hex
  have hspec : ((state start (t+k)).1+(state start (t+k)).2)%2=1 := Nat.find_spec hex
  have hprev (j : ℕ) (hj : j<k) : ((state start (t+j)).1+(state start (t+j)).2)%2=0 := by
    have hn := Nat.find_min hex hj
    omega
  have hk : 1≤k := by
    by_contra! hh
    have he : k=0 := by omega
    rw [he,Nat.add_zero] at hspec
    unfold BothOdd at ho
    omega
  have hoddFirst (j : ℕ) (hj : j≤k) : (state start (t+j)).1%2=1 := by
    induction j with
    | zero => exact ho.1
    | succ j ih =>
      have h1 := ih (by omega)
      have h2 := hprev j (by omega)
      rw [show t+(j+1)=t+j+1 by omega,state_succ]
      change (state start (t+j)).2%2=1
      omega
  have hh:=hoddFirst k le_rfl
  exact ⟨k,hk,⟨hh,by omega⟩,hprev⟩

#print axioms both_odd_exit
#print axioms nonperiodic_eventual_large_sum

lemma first_odd_even_exit (start : ℕ × ℕ) (hn : ¬PairEventuallyPeriodic start)
    (M : ℕ) (hbig : ∀ n,M≤n→2<(state start n).1+(state start n).2) :
    ∃ t : ℕ, M<t ∧ OddEven (state start t) := by
  obtain ⟨k,hk⟩ := future_odd_sum start hn M hbig (M+1) (by omega)
  let t:=M+1+k
  change ((state start t).1+(state start t).2)%2=1 at hk
  by_cases ho : OddEven (state start t)
  · exact ⟨t,by dsimp [t]; omega,ho⟩
  · have h1 : (state start t).1%2=0 ∧ (state start t).2%2=1 := by
      unfold OddEven at ho
      omega
    have h2 : BothOdd (state start (t+1)) := by
      rw [state_succ]
      exact ⟨h1.2,subprimeValue_odd _ hk⟩
    obtain ⟨j,hj,hExit,_⟩ := both_odd_exit start hn M hbig (t+1) (by dsimp [t]; omega) h2
    exact ⟨t+1+j,by dsimp [t]; omega,hExit⟩

lemma next_odd_even_exit (start : ℕ × ℕ) (hn : ¬PairEventuallyPeriodic start)
    (M : ℕ) (hbig : ∀ n,M≤n→2<(state start n).1+(state start n).2)
    (t : ℕ) (ht : M<t) (ho : OddEven (state start t)) :
    ∃ k : ℕ, 1≤k ∧ OddEven (state start (k+2+t)) ∧
      (∀ j, j<k → ((state start (t+2+j)).1+(state start (t+2+j)).2)%2=0) := by
  have h2 : BothOdd (state start (t+2)) := by
    rw [show t+2=t+1+1 by omega,state_succ,state_succ]
    exact (odd_even_mixed _ ho).2.2
  obtain ⟨k,hk,he,hprev⟩ := both_odd_exit start hn M hbig (t+2) (by omega) h2
  exact ⟨k,hk,by rwa [show k+2+t=t+2+k by omega],hprev⟩

/-- Exact productive sample decomposition, with the existing potential theorem's
mixed-sum and averaging contracts. No assumption on number of averages. -/
structure ActualSegments (start : ℕ × ℕ) (time k : ℕ→ℕ) : Prop where
  timeStep : ∀ n,time (n+1)=k n+2+time n
  positiveLength : ∀ n,1≤k n
  avgSteps : ∀ n j, j < k n →
    let x := (step^[j]) (step (step (samples start time n)))
    (x.1+x.2)%2=0 ∧ 2<x.1+x.2
  cone : ∀ n,(samples start time n).1≤2*(samples start time n).2
  mix : ∀ n,let x := samples start time n
    1<x.1+x.2 ∧ (x.1+x.2)%2=1 ∧
    1<x.2+subprimeValue (x.1+x.2) ∧ (x.2+subprimeValue (x.1+x.2))%2=1

/-- Every positive orbit without an eventual period has infinitely many full runs. -/
theorem nonperiodic_actual_segments (start : ℕ × ℕ) (hs : 0<start.1) (ht : 0<start.2)
    (hn : ¬ PairEventuallyPeriodic start) : ∃ time k : ℕ→ℕ, ActualSegments start time k := by
  classical
  obtain ⟨M,hbig⟩:=nonperiodic_eventual_large_sum start hs ht hn
  obtain ⟨t0,ht0,h0⟩:=first_odd_even_exit start hn M hbig
  let T := {t : ℕ // M<t ∧ OddEven (state start t)}
  let pick (t : T) := Classical.choose (next_odd_even_exit start hn M hbig t.val t.property.1 t.property.2)
  have hPick (t : T) : 1≤pick t ∧ OddEven (state start (pick t+2+t.val)) ∧
      (∀ j,j<pick t → ((state start (t.val+2+j)).1+(state start (t.val+2+j)).2)%2=0) :=
    Classical.choose_spec (next_odd_even_exit start hn M hbig t.val t.property.1 t.property.2)
  let next (t : T) : T := ⟨pick t+2+t.val,by have h:=t.property.1; omega,(hPick t).2.1⟩
  let seq (n : ℕ) : T := (next^[n]) ⟨t0,ht0,h0⟩
  let time := fun n => (seq n).val
  let k := fun n => pick (seq n)
  have hnext (n : ℕ) : seq (n+1)=next (seq n) := by simp [seq,Function.iterate_succ_apply']
  refine ⟨time,k,?_⟩
  constructor
  · intro n
    exact congrArg Subtype.val (hnext n)
  · intro n
    exact (hPick (seq n)).1
  · intro n j hj
    have he : (step^[j]) (step (step (samples start time n)))=state start (time n+2+j) := by
      rw [state_add start (time n+2) j,show time n+2=time n+1+1 by omega,state_succ,state_succ]
      rfl
    rw [he]
    have h1 := (hPick (seq n)).2.2 j hj
    have h2 := hbig (time n+2+j) (by have h3: M<time n := (seq n).property.1; omega)
    exact ⟨h1,h2⟩
  · intro n
    exact odd_even_state_cone start M hbig (time n) (seq n).property.1 (seq n).property.2
  · intro n
    have hm := odd_even_mixed _ (seq n).property.2
    have h1 := hbig (time n) (by have h2 : M<time n := (seq n).property.1; omega)
    have h2 := hbig (time n+1) (by have h3 : M<time n := (seq n).property.1; omega)
    rw [state_succ] at h2
    change 2<(state start (time n)).2+subprimeValue ((state start (time n)).1+(state start (time n)).2) at h2
    change 1<(state start (time n)).1+(state start (time n)).2 ∧ ((state start (time n)).1+(state start (time n)).2)%2=1 ∧
      1<(state start (time n)).2+subprimeValue ((state start (time n)).1+(state start (time n)).2) ∧
      ((state start (time n)).2+subprimeValue ((state start (time n)).1+(state start (time n)).2))%2=1
    exact ⟨by omega,hm.1,by omega,hm.2.1⟩

/-- The only remaining obstruction in the deterministic frequency approach
is unbounded accumulated charge-credit deficit. -/
theorem nonperiodic_unbounded_frequency_deficit (start : ℕ × ℕ) (hs : 0<start.1) (ht : 0<start.2)
    (hn : ¬ PairEventuallyPeriodic start) :
    ∃ time k : ℕ→ℕ, ActualSegments start time k ∧
      ∀ K : ℕ, ∃ n : ℕ, credits (samples start time) n+K<charges (samples start time) n := by
  obtain ⟨time,k,h⟩:=nonperiodic_actual_segments start hs ht hn
  refine ⟨time,k,h,?_⟩
  intro K
  by_contra! hfreq
  exact hn (actual_frequency_periodic start time k h.timeStep h.positiveLength h.avgSteps h.cone h.mix K hfreq)

#print axioms nonperiodic_actual_segments
#print axioms nonperiodic_unbounded_frequency_deficit

lemma subprimeValue_dvd (n : ℕ) : subprimeValue n∣n := by
  unfold subprimeValue
  split
  · exact dvd_rfl
  · exact ⟨n.minFac,(Nat.div_mul_cancel (Nat.minFac_dvd n)).symm⟩

lemma step_gcd_dvd (x : ℕ × ℕ) : (step x).1.gcd (step x).2∣x.1.gcd x.2 := by
  let g:=x.2.gcd (subprimeValue (x.1+x.2))
  have hgT : g∣x.2 := Nat.gcd_dvd_left _ _
  have hgS : g∣x.1+x.2 := (Nat.gcd_dvd_right _ _).trans (subprimeValue_dvd _)
  have hgU : g∣x.1 := by
    simpa using Nat.dvd_sub hgS hgT
  exact Nat.dvd_gcd hgU hgT

lemma gcd_ge_two_composite_bound (x : ℕ × ℕ) (hx : 0<x.1) (hy : 0<x.2)
    (hg : 2≤x.1.gcd x.2) : 2*subprimeValue (x.1+x.2)≤x.1+x.2 := by
  let n:=x.1+x.2
  have hnp : ¬n.Prime := by
    intro hp
    have hd : x.1.gcd x.2∣n := Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have he := (Nat.dvd_prime hp).mp hd
    have hle := Nat.le_of_dvd hx (Nat.gcd_dvd_left x.1 x.2)
    dsimp [n] at he
    omega
  have hmin : 2≤n.minFac := (Nat.minFac_prime (by dsimp [n]; omega : n≠1)).two_le
  change 2*subprimeValue n≤n
  simp only [subprimeValue,hnp,ite_false]
  have hm := Nat.mul_le_mul_left (n/n.minFac) hmin
  have hd := Nat.div_mul_le_self n n.minFac
  nlinarith only [hm,hd]

/-- Every positive nonperiodic orbit eventually consists entirely of coprime
consecutive pairs. Persistent common divisor >=2 would force all sums composite
and hence all terms below the starting maximum. -/
theorem nonperiodic_eventual_coprime (start : ℕ × ℕ) (hs : 0<start.1) (ht : 0<start.2)
    (hn : ¬PairEventuallyPeriodic start) :
    ∃ M : ℕ,∀ n,M≤n→(state start n).1.Coprime (state start n).2 := by
  have he : ∃ m : ℕ,(state start m).1.Coprime (state start m).2 := by
    by_contra! hh
    let B := max start.1 start.2
    have hbound (n : ℕ) : (state start n).1≤B ∧ (state start n).2≤B := by
      induction n with
      | zero => exact ⟨le_max_left _ _,le_max_right _ _⟩
      | succ n ih =>
        have hpos := state_positive start hs ht n
        have hg : 2≤(state start n).1.gcd (state start n).2 := by
          have hgp : 0<(state start n).1.gcd (state start n).2 := Nat.gcd_pos_of_pos_left _ hpos.1
          have hne : (state start n).1.gcd (state start n).2≠1 := hh n
          omega
        have h := gcd_ge_two_composite_bound _ hpos.1 hpos.2 hg
        rw [state_succ]
        exact ⟨ih.2,by change subprimeValue ((state start n).1+(state start n).2)≤B; omega⟩
    apply hn
    apply bounded_samples_periodic start id strictMono_id ((51*B:ℕ):ℚ)
    intro n
    have h:=hbound n
    change (W (state start n):ℚ)≤((51*B:ℕ):ℚ)
    exact_mod_cast (show W (state start n)≤51*B from by unfold W; omega)
  obtain ⟨M,hM⟩:=he
  refine ⟨M,?_⟩
  have h (k : ℕ) : (state start (M+k)).1.Coprime (state start (M+k)).2 := by
    induction k with
    | zero => exact hM
    | succ k ih =>
      rw [show M+(k+1)=M+k+1 by omega,state_succ]
      have h := step_gcd_dvd (state start (M+k))
      have hi : (state start (M+k)).1.gcd (state start (M+k)).2=1 := ih
      rw [hi] at h
      exact Nat.dvd_one.mp h
  intro n hn'
  simpa [Nat.add_sub_of_le hn'] using h (n-M)

lemma avg_dist_halving (x : ℕ × ℕ) (he : (x.1+x.2)%2=0) :
    2*Nat.dist (avg x).1 (avg x).2=Nat.dist x.1 x.2 := by
  obtain ⟨s,t⟩:=x
  simp [avg,Nat.dist]
  omega

lemma avg_linear_invariant (x : ℕ × ℕ) (he : (x.1+x.2)%2=0) :
    (avg x).1+2*(avg x).2=x.1+2*x.2 := by
  obtain ⟨s,t⟩:=x
  simp [avg]
  omega

/-- In an averaging run, the exit occurs exactly at the two-adic valuation
of the difference of the initial two odd terms. The weighted sum s+2t is
preserved. No heuristic or division floor is used in this identity. -/
theorem averaging_exit_exact (start : ℕ × ℕ) (t k : ℕ)
    (havg : ∀ j,j<k → ((state start (t+j)).1+(state start (t+j)).2)%2=0 ∧
      2<(state start (t+j)).1+(state start (t+j)).2)
    (hexit : OddEven (state start (t+k))) :
    (Nat.dist (state start t).1 (state start t).2).factorization 2=k ∧
    (state start (t+k)).1+2*(state start (t+k)).2=(state start t).1+2*(state start t).2 := by
  have hD (j : ℕ) (hj : j≤k) :
      Nat.dist (state start t).1 (state start t).2=
        2^j*Nat.dist (state start (t+j)).1 (state start (t+j)).2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := havg j (by omega)
      have h' := avg_dist_halving (state start (t+j)) h.1
      rw [show t+(j+1)=t+j+1 by omega,state_succ,step_even_eq_avg _ h.1 h.2]
      rw [pow_succ]
      calc _ = 2^j*Nat.dist (state start (t+j)).1 (state start (t+j)).2 := ih (by omega)
           _ = _ := by rw [←h']; ring
  have hW (j : ℕ) (hj : j≤k) :
      (state start (t+j)).1+2*(state start (t+j)).2=(state start t).1+2*(state start t).2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := havg j (by omega)
      rw [show t+(j+1)=t+j+1 by omega,state_succ,step_even_eq_avg _ h.1 h.2,
        avg_linear_invariant _ h.1,ih (by omega)]
  let d:=Nat.dist (state start (t+k)).1 (state start (t+k)).2
  have hdo : d%2=1 := by
    have h := hexit
    unfold OddEven at h
    dsimp [d,Nat.dist]
    omega
  have hd : d≠0 := by omega
  have hdf : d.factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd (by
    intro hh; have := Nat.dvd_iff_mod_eq_zero.mp hh; omega)
  have heq : Nat.dist (state start t).1 (state start t).2 = 2^k*d := hD k le_rfl
  refine ⟨?_,hW k le_rfl⟩
  rw [heq,Nat.factorization_mul (by positivity : 2^k≠0) hd,Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,hdf,add_zero]

#print axioms nonperiodic_eventual_coprime
#print axioms averaging_exit_exact
end SubprimeIndependent
