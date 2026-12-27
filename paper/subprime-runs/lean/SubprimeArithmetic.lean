import SubprimeOperator

namespace SubprimeIndependent.Envelope

/-- The proxy divisor is 1 for a prime sum. For a composite it is 3,
5 or 7, chosen to give both a size bound and the quotient modulo 3. -/
lemma choose_proxy (n : ℕ) (hn : 3<n) (ho : n%2=1) :
    ∃ i u : ℕ, i<3 ∧ 0<u ∧ u * subprimeValue n ≤ n ∧
      pick (n%3) i = (u,subprimeValue n%3) ∧
      isOne u = (if n.Prime then 1 else 0) := by
  by_cases hp : n.Prime
  · have h := prime_big_not_three n hp hn
    exact ⟨0,1,by simp [pick,h,subprimeValue,hp,isOne]⟩
  have hm := val_odd_composite n (by omega) ho hp
  by_cases h : n%3=0
  · refine ⟨subprimeValue n%3,3,by omega, by decide,hm,?_,?_⟩
    · simp [pick,h]
    · simp [isOne,hp]
  have hfac : n.minFac * subprimeValue n = n := by
    rw [subprimeValue,ite_eq_right hp,Nat.mul_div_cancel' (Nat.minFac_dvd n)]
  have hres : (n.minFac%3 * (subprimeValue n%3))%3=n%3 := by
    rw [← Nat.mul_mod,hfac]
  have hlow := (Nat.minFac_prime (by omega : n≠1)).two_le
  have he : n.minFac%2=1 := by
    have hne : ¬2 ∣ n.minFac := fun hx => by
      have := Nat.dvd_trans hx (Nat.minFac_dvd n)
      omega
    omega
  have hf := Nat.mod_lt n.minFac (show 0<3 by decide)
  have hne : n.minFac%3≠0 := by
    intro heq
    simp [heq] at hres
    exact h hres.symm
  rcases (show n.minFac%3=2 ∨ n.minFac%3=1 by omega) with h2|h1
  · rw [h2] at hres
    refine ⟨1,5,by decide,by decide,?_,?_,by simp [isOne,hp]⟩
    · exact (Nat.mul_le_mul_right _ (show 5≤n.minFac by omega)).trans_eq hfac
    · simp only [pick, ite_eq_right h, show ¬(1:ℕ)=0 by decide, ite_false, ite_true]
      exact Prod.ext rfl (by simp; omega)
  · rw [h1] at hres
    refine ⟨2,7,by decide,by decide,?_,?_,by simp [isOne,hp]⟩
    · exact (Nat.mul_le_mul_right _ (show 7≤n.minFac by omega)).trans_eq hfac
    · simp only [pick, ite_eq_right h, show ¬(2:ℕ)=0 by decide,
        show ¬(2:ℕ)=1 by decide, ite_false]
      exact Prod.ext rfl (by simp; omega)

lemma of_coprime {s t : ℕ} (h : Nat.Coprime s t) : s%3≠0 ∨ t%3≠0 := by
  by_contra! hbad
  have hd : 3 ∣ s.gcd t := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr hbad.1)
    (Nat.dvd_iff_mod_eq_zero.mpr hbad.2)
  rw [h.gcd_eq_one] at hd
  omega

theorem run_bound {x : V} {k : ℕ} (hk : 1≤k) (hst : x.1 ≤ 2*x.2)
    (hs : 3<x.1+x.2) (ht : 3<(step x).1+(step x).2)
    (h1 : (x.1+x.2)%2=1) (h2 : ((step x).1+(step x).2)%2=1)
    (hco : x.1.Coprime x.2) (he : EvenRun (step (step x)) k) :
    scale * potential (mixedRun x k) ≤ cost (mixedCount x) * potential x := by
  obtain ⟨s,t⟩ := x
  obtain ⟨i,u,hi,hu,hc,hp,hpu⟩ := choose_proxy (s+t) hs h1
  obtain ⟨j,v,hj,hv,hd,hq,hqv⟩ := choose_proxy (t+subprimeValue (s+t)) ht h2
  rw [Nat.add_mod s t 3] at hp
  rw [Nat.add_mod t (subprimeValue (s+t)) 3] at hq
  have hh := operator hst hu hv hc hd (of_coprime hco) hi hj hp hq hk he
  rw [hpu,hqv] at hh
  exact hh

lemma sample_strict {start : V} {time k : ℕ → ℕ} (hc : ActualSegments start time k) :
    StrictMono time := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [hc.timeStep]
  omega

lemma actual_even {start : V} {time k : ℕ → ℕ} (hc : ActualSegments start time k)
    (n : ℕ) : EvenRun (step (step (samples start time n))) (k n) := by
  intro j hj
  rw [← avg_actual _ j (fun a ha => hc.avgSteps n a (by omega))]
  exact (hc.avgSteps n j hj).1

open Filter

/-- No bounded box contains infinitely many states of a nonperiodic orbit. -/
lemma escape {start : V} (hn : ¬PairEventuallyPeriodic start) :
    Tendsto (fun i => (state start i).1+(state start i).2) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have hf : Set.Finite {i | (state start i).1+(state start i).2 < b} := by
    have hf := ((Set.finite_Iic b).prod (Set.finite_Iic b)).preimage
      (nonperiodic_state_injective start hn).injOn
    apply hf.subset
    intro i hi
    change (state start i).1+(state start i).2 < b at hi
    exact ⟨show (state start i).1 ≤ b by omega, show (state start i).2 ≤ b by omega⟩
  obtain ⟨N,hN⟩ := hf.bddAbove
  filter_upwards [eventually_gt_atTop N] with i hi
  exact le_of_not_gt fun h => hi.not_ge (hN h)

theorem eventual_bound (start : V) (hs : 0<start.1) (ht : 0<start.2)
    (hn : ¬PairEventuallyPeriodic start) {time k : ℕ → ℕ} (hc : ActualSegments start time k) :
    ∀ᶠ i in atTop, scale * potential (samples start time (i+1)) ≤
       cost (mixedCount (samples start time i)) * potential (samples start time i) := by
  obtain ⟨M,hM⟩ := nonperiodic_eventual_coprime start hs ht hn
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((escape hn).eventually (eventually_gt_atTop 3))
  have htime := sample_strict hc
  filter_upwards [eventually_ge_atTop (max M N)] with i hi
  have hi' : i ≤ time i := htime.id_le i
  have h0 : 3<(step (samples start time i)).1+(step (samples start time i)).2 := by
    have hh := hN (time i+1) (by omega)
    change 3<(state start (time i+1)).1+(state start (time i+1)).2 at hh
    rw [state_succ] at hh
    exact hh
  have hm := hc.mix i
  rw [actual_sample_run start time k hc.timeStep hc.avgSteps i]
  exact run_bound (hc.positiveLength i) (hc.cone i) (hN (time i) (by omega)) h0
    hm.2.1 hm.2.2.2 (hM (time i) (by omega)) (actual_even hc i)

#print axioms choose_proxy
#print axioms run_bound
#print axioms escape
#print axioms eventual_bound

end SubprimeIndependent.Envelope
