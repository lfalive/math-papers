import Mathlib
namespace SubprimeIndependent

def subprimeValue (n : ℕ) : ℕ := if n.Prime then n else n/n.minFac
def step (x : ℕ × ℕ) : ℕ × ℕ := (x.2,subprimeValue (x.1+x.2))
def avg (x : ℕ × ℕ) : ℕ × ℕ := (x.2,(x.1+x.2)/2)
def W (x : ℕ × ℕ) : ℕ := 16*x.1+35*x.2

lemma val_le (n : ℕ) : subprimeValue n  ≤  n := by
  unfold subprimeValue
  split
  · rfl
  · exact Nat.div_le_self _ _

lemma val_odd_composite (n : ℕ) (hn : 1 < n) (ho : n%2=1) (h : ¬n.Prime) :
    3*subprimeValue n  ≤  n := by
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have h2 : 3 ≤ n.minFac := by
    have hbase := hp.two_le
    by_contra! hh
    have hEq : n.minFac=2 := by omega
    have hd := Nat.minFac_dvd n
    rw [hEq] at hd
    omega
  unfold subprimeValue
  rw [ite_eq_right h]
  have hh := Nat.mul_le_mul_right (n/n.minFac) h2
  have hdiv := Nat.div_mul_le_self n n.minFac
  rw [mul_comm n.minFac] at hh
  rw [mul_comm 3]
  omega

lemma avg_weight_one (c d : ℕ) : 2*W (avg (c,d))  ≤  35*c+67*d := by
  simp [avg,W]
  omega

lemma avg_weight_two (c d : ℕ) : 4*W (avg (avg (c,d)))  ≤  67*c+137*d := by
  simp [avg,W]
  omega

lemma avg_weight_recur (x : ℕ × ℕ) :
    2*W (avg (avg x))  ≤  W x+W (avg x) := by
  obtain ⟨c,d⟩ := x
  simp [avg,W]
  omega

theorem avg_weight_iter_bound (x : ℕ × ℕ) (k : ℕ) (hk : 1 ≤ k) :
    W ((avg^[k]) x)  ≤  max (W (avg x)) (W (avg (avg x))) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _|k
    · omega
    rcases k with _|k
    · simp
    rcases k with _|k
    · simp [Function.iterate_succ_apply']
    have h1 := ih (k+1) (by omega) (by omega)
    have h2 := ih (k+2) (by omega) (by omega)
    have hr := avg_weight_recur ((avg^[k+1]) x)
    rw [←Function.iterate_succ_apply' avg (k+1) x,←Function.iterate_succ_apply' avg (k+2) x] at hr
    change 2*W ((avg^[k+1+1+1]) x) ≤ W ((avg^[k+1]) x)+W ((avg^[k+1+1]) x) at hr
    change W ((avg^[k+1+1]) x) ≤ _ at h2
    omega

def mixedCount (x : ℕ × ℕ) : ℕ :=
  (if (x.1+x.2).Prime then 1 else 0) +
  (if ((step x).1+(step x).2).Prime then 1 else 0)

def mixedRun (x : ℕ × ℕ) (k : ℕ) : ℕ × ℕ :=
  (avg^[k]) (step (step x))

/-- Two mixed odd sums followed by any positive number of averages;
no upper bound on the run length. The potential improves the original
run-maximum heuristic factors of Guy--Khovanova--Salazar. -/
theorem mixed_run_weight_bounds (s t k : ℕ) (hst : s ≤ 2*t)
    (hk : 1 ≤ k) (h1 : 1<s+t) (ho1 : (s+t)%2=1)
    (h2 : 1<t+subprimeValue (s+t)) (ho2 : (t+subprimeValue (s+t))%2=1) :
    let x := (s,t)
    let y := mixedRun x k
    (mixedCount x=2 → 5*W y ≤ 14*W x) ∧
    (mixedCount x=1 → 2*W y ≤ 3*W x) ∧
    (mixedCount x=0 → 200*W y ≤ 119*W x) := by
  dsimp only
  let c := subprimeValue (s+t)
  let d := subprimeValue (t+c)
  have hc := val_le (s+t)
  have hd := val_le (t+c)
  change c ≤ s+t at hc
  change d ≤ t+c at hd
  have hfirst := avg_weight_one c d
  have hsecond := avg_weight_two c d
  have hmax := avg_weight_iter_bound (c,d) k hk
  have hbound : W (mixedRun (s,t) k)  ≤  max (W (avg (c,d))) (W (avg (avg (c,d)))) := hmax
  let z := W (mixedRun (s,t) k)
  change z  ≤  max (W (avg (c,d))) (W (avg (avg (c,d)))) at hbound
  change (_ → 5*z ≤ 14*(16*s+35*t)) ∧ (_ → 2*z ≤ 3*(16*s+35*t)) ∧
    (_ → 200*z ≤ 119*(16*s+35*t))
  by_cases hp : (s+t).Prime
  · have hc' : c=s+t := by simp [c,subprimeValue,hp]
    by_cases hq : (t+c).Prime
    · have hd' : d=t+c := by simp [d,subprimeValue,hq]
      have hm : mixedCount (s,t)=2 := by simp [mixedCount,step,hp,hq,c]
      rw [hm]
      constructor
      · intro _
        rcases le_max_iff.mp hbound with h|h <;> omega
      · simp
    · have hd' : 3*d ≤ t+c := val_odd_composite _ h2 ho2 hq
      have hm : mixedCount (s,t)=1 := by simp [mixedCount,step,hp,hq,c]
      rw [hm]
      constructor
      · simp
      · constructor
        · intro _
          rcases le_max_iff.mp hbound with h|h <;> omega
        · simp
  · have hc' : 3*c ≤ s+t := val_odd_composite _ h1 ho1 hp
    by_cases hq : (t+c).Prime
    · have hd' : d=t+c := by simp [d,subprimeValue,hq]
      have hm : mixedCount (s,t)=1 := by simp [mixedCount,step,hp,hq,c]
      rw [hm]
      constructor
      · simp
      · constructor
        · intro _
          rcases le_max_iff.mp hbound with h|h <;> omega
        · simp
    · have hd' : 3*d ≤ t+c := val_odd_composite _ h2 ho2 hq
      have hm : mixedCount (s,t)=0 := by simp [mixedCount,step,hp,hq,c]
      rw [hm]
      constructor
      · simp
      · constructor
        · simp
        · intro _
          rcases le_max_iff.mp hbound with h|h <;> omega

#print axioms mixed_run_weight_bounds
end SubprimeIndependent
