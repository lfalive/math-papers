import LayerCover

namespace VisitWalk
open Finset

/-- Number of zeroes in the binary expansion, without leading zeroes.
The expansion of 0 is empty. -/
def zeros (j : ℕ) : ℕ :=
  if j = 0 then 0 else zeros (j/2) + (1 - j%2)
termination_by j
decreasing_by omega

@[simp] theorem zeros_zero : zeros 0 = 0 := by rw [zeros]; simp

theorem zeros_even {k : ℕ} (hk : 0 < k) : zeros (2*k) = zeros k + 1 := by
  rw [zeros,ite_eq_right (by omega), show 2*k/2 = k by omega, show 2*k%2 = 0 by omega]

theorem zeros_odd (k : ℕ) : zeros (2*k+1) = zeros k := by
  rw [zeros,ite_eq_right (by omega), show (2*k+1)/2 = k by omega,
      show (2*k+1)%2 = 1 by omega]
  rfl

def cost (k : ℕ) := ∑ j ∈ range k, zeros j

@[simp] theorem cost_zero : cost 0 = 0 := by simp [cost]

theorem cost_succ (k : ℕ) : cost (k+1) = cost k + zeros k := sum_range_succ _ _

theorem cost_even {k : ℕ} (hk : 0 < k) : cost (2*k) + 1 = 2*cost k + k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      rw [show 2*(0+1) = 1+1 by omega, cost_succ 1, cost_succ 0,
        show (1:ℕ) = 2*0+1 by rfl, zeros_odd]
      simp
    have hkp : 0 < k := by omega
    specialize ih hkp
    rw [show 2*(k+1) = 2*k+1+1 by omega,cost_succ,cost_succ (2*k),
        zeros_odd,zeros_even hkp,cost_succ k]
    omega

theorem cost_odd (k : ℕ) : cost (2*k+1) = cost k + cost (k+1) + k := by
  by_cases h : k = 0
  · subst k; simp
  have hk : 0 < k := by omega
  rw [cost_succ,zeros_even hk,cost_succ k]
  have := cost_even hk; omega

theorem cost_sum (d k : ℕ) (hk : k ≤ 2^(d+1)) : 2*cost k ≤ k*d := by
  induction d generalizing k with
  | zero =>
    have h : k ≤ 2 := by omega
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · simp
    · simp [cost_succ]
    · rw [show (2:ℕ)=1+1 by rfl,cost_succ 1,cost_succ 0,
        show (1:ℕ)=2*0+1 by rfl,zeros_odd]
      simp
  | succ d ih =>
    rw [pow_succ] at hk
    by_cases h : k = 0
    · subst k; simp
    rcases (show ∃ k' : ℕ, k = 2*k' ∨ k = 2*k'+1 from
      ⟨k/2,by omega⟩) with ⟨a,rfl | rfl⟩
    · have ha := ih a (by omega)
      have he := cost_even (show 0<a by omega)
      nlinarith
    · have ha := ih a (by omega)
      have hb := ih (a+1) (by omega)
      rw [cost_odd]
      nlinarith

theorem cost_clog (n : ℕ) : cost (2*n) ≤ n*Nat.clog 2 n := by
  by_cases hn : n ≤ 1
  · rcases (show n=0 ∨ n=1 by omega) with rfl | rfl
    · simp
    · have := cost_even (show (0:ℕ)<1 by decide)
      rw [cost_succ 0, cost_zero, zeros_zero] at this
      omega
  have h := Nat.clog_pos (b:=2) (by omega) (not_le.mp hn)
  have h' := Nat.le_pow_clog (b:=2) (by omega) n
  generalize he : Nat.clog 2 n = d at *
  cases d with
  | zero => omega
  | succ d =>
    have hc := cost_sum d n h'
    have hv := cost_even (show 0<n by omega)
    rw [Nat.mul_succ]
    omega

variable {n t : ℕ} {C : ℕ → Finset ℤ}

/-- Write a site in layer m as x = m-j with 0 ≤ j < 2m.
Each binary zero of j costs at most one descent through the layers. -/
theorem Cover.binary (hc : Cover n C) (j m : ℕ) (hj : j < 2*m)
    (hz : m + zeros j ≤ n) : (m:ℤ) - j ∈ C m := by
  induction j using Nat.strong_induction_on generalizing m with
  | ind j ih =>
    by_cases h : j = 0
    · subst j
      have h₀ := hc.weaken (show m ≤ n by omega) hc.root (by simp; omega)
      simpa [shift] using hc.step m _ h₀
    let i := j/2
    have hij : i < j := by unfold i; omega
    by_cases he : j = 2*i
    · rw [he,zeros_even (by omega)] at hz
      have hx := ih i hij (m+1) (by omega) (by omega)
      have hv := hc.step _ _ hx
      rw [show shift (m+1) (↑(m+1 : ℕ)-i) = (m:ℤ)-j by
        rw [shift,ite_eq_left (by omega)]; omega] at hv
      exact hc.lower _ _ hv (by rw [box,mem_Icc]; omega)
    · have ho : j = 2*i+1 := by unfold i; omega
      rw [ho,zeros_odd] at hz
      have hx := ih i hij m (by omega) hz
      have hv := hc.step _ _ hx
      rw [show shift m (↑m-i) = (m:ℤ)-j by
        rw [shift,ite_eq_left (by omega)]; omega] at hv
      exact hv

theorem Cover.row_bound (hc : Cover n C) (m : ℕ) (hm : m ≤ n) :
    (box m).card ≤ (C m).card + ∑ j ∈ range (2*n), if n < m+zeros j then 1 else 0 := by
  let good := fun j => m + zeros j ≤ n
  have hcard : ((range (2*m)).filter good).card ≤ (C m).card := by
    apply card_le_card_of_injOn (fun j : ℕ => (m:ℤ)-j)
    · intro j hj
      exact hc.binary j m (mem_range.mp (mem_filter.mp hj).1) (mem_filter.mp hj).2
    · intro j hj k hk e
      change (m:ℤ)-j = (m:ℤ)-k at e
      omega
  have ha := card_filter_add_card_filter_not (s:=range (2*m)) good
  have hb := card_le_card (filter_subset_filter (fun j => ¬ good j)
    (range_mono (show 2*m ≤ 2*n by omega)))
  rw [card_range] at ha
  rw [card_filter (fun j => ¬ good j) (range (2*n))] at hb
  simp only [good, not_le] at hb ha hcard
  rw [size_box]
  omega

theorem Cover.upper_loss (hc : Cover n C) : n*(n+1) ≤ mass n C + cost (2*n) := by
  have h := sum_le_sum (s:=range (n+1)) (fun m hm =>
    hc.row_bound m (Nat.le_of_lt_succ (mem_range.mp hm)))
  rw [box_sum, sum_add_distrib, sum_comm (s:=range (n+1)) (t:=range (2*n))] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  apply sum_le_sum
  intro j _
  rw [← card_filter]
  have he : ((range (n+1)).filter fun m => n < m + zeros j).card ≤ (range (zeros j)).card := by
    apply card_le_card_of_injOn (fun m => n-m)
    · intro m hm
      obtain ⟨hm,h'⟩ := mem_filter.mp hm
      have := mem_range.mp hm
      exact mem_range.mpr (show n - m < zeros j by omega)
    · intro a ha b hb e
      have h₁ := mem_range.mp (mem_filter.mp ha).1
      have h₂ := mem_range.mp (mem_filter.mp hb).1
      change n-a=n-b at e
      omega
  rwa [card_range] at he

theorem binary_bound (hn : 0 < n) (ht : time n = some t) :
    n*(n+1) ≤ t + n*Nat.clog 2 n := by
  have h := (cover_fired hn ht).upper_loss
  rw [mass,← time_eq (index_time.mp ht).2.le] at h
  exact h.trans (Nat.add_le_add_left (cost_clog n) _)

#print axioms cost_clog
#print axioms Cover.binary
#print axioms Cover.upper_loss
#print axioms binary_bound

end VisitWalk
