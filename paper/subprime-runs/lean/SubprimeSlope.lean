import SubprimeArithmetic

namespace SubprimeIndependent.Envelope

def R : ℕ := 10000330689
def D : ℕ := 10000000000

set_option maxRecDepth 8192 in
theorem slope :
    cost 0 * R^15809 ≤ scale * D^15809 ∧
    cost 1 * D^9191 ≤ scale * R^9191 ∧
    cost 2 * D^29867 ≤ scale * R^29867 := by
  decide +kernel


noncomputable def ratio : ℝ := R / (D : ℝ)

lemma ratio_gt : 1 < ratio := by norm_num [ratio, R, D]

lemma ratio_pos : 0 < ratio := lt_trans zero_lt_one ratio_gt

lemma cost_zero : (cost 0:ℝ) * ratio^15809 ≤ scale := by
  have hd : 0 < (D:ℝ) := by norm_num [D]
  rw [ratio,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact_mod_cast slope.1

lemma cost_one : (cost 1:ℝ) ≤ scale * ratio^9191 := by
  have hd : 0 < (D:ℝ) := by norm_num [D]
  rw [ratio,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact_mod_cast slope.2.1

lemma cost_two : (cost 2:ℝ) ≤ scale * ratio^29867 := by
  have hd : 0 < (D:ℝ) := by norm_num [D]
  rw [ratio,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact_mod_cast slope.2.2

def pair (h : ℕ) := if h=2 then 1 else 0

theorem rate_bound (h : ℕ) (hh : h≤2) :
    (cost h:ℝ) * ratio^(15809 + 4324*pair h) ≤ scale * ratio^(25000*h) := by
  have hr := ratio_pos
  interval_cases h
  · rw [Nat.mul_zero,pow_zero,mul_one]
    exact cost_zero
  · rw [show 15809+4324*pair 1 = 15809 by decide,
        show (25000:ℕ)*1 = 9191+15809 by decide]
    rw [pow_add ratio 9191 15809, ← mul_assoc (scale:ℝ) _ _]
    exact mul_le_mul_of_nonneg_right cost_one (by positivity)
  · rw [show 15809+4324*pair 2 = 20133 by decide,
        show (25000:ℕ)*2 = 29867+20133 by decide]
    rw [pow_add ratio 29867 20133, ← mul_assoc (scale:ℝ) _ _]
    exact mul_le_mul_of_nonneg_right cost_two (by positivity)

lemma scaled_bound (p q h : ℕ) (hh : h≤2) (hb : scale*q ≤ cost h*p) :
    (q:ℝ) * ratio^(15809 + 4324*pair h) ≤ p * ratio^(25000*h) := by
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  have hr := ratio_pos
  have hb' : (scale:ℝ)*q ≤ cost h*p := by exact_mod_cast hb
  apply le_of_mul_le_mul_left _ hs
  calc
    _ = ((scale:ℝ)*q)*ratio^(15809+4324*pair h) := by rw [mul_assoc]
    _ ≤ ((cost h:ℝ)*p)*ratio^(15809+4324*pair h) := by gcongr
    _ = (cost h*ratio^(15809+4324*pair h)) * (p:ℝ) := by ac_rfl
    _ ≤ (scale*ratio^(25000*h)) * (p:ℝ) :=
      mul_le_mul_of_nonneg_right (rate_bound h hh) (by positivity)
    _ = _ := by ac_rfl

def doubles (xs : ℕ → V) : ℕ → ℕ
  | 0 => 0
  | n+1 => doubles xs n + pair (mixedCount (xs n))

def lower (xs : ℕ → V) (n : ℕ) := 15809*n + 4324*doubles xs n

def upper (xs : ℕ → V) (n : ℕ) := 25000*charges xs n

lemma lower_succ (xs : ℕ → V) (n : ℕ) :
    lower xs (n+1) = lower xs n + (15809 + 4324*pair (mixedCount (xs n))) := by
  rw [lower,lower,doubles]
  omega

lemma upper_succ (xs : ℕ → V) (n : ℕ) :
    upper xs (n+1) = upper xs n + 25000*mixedCount (xs n) := by
  rw [upper,upper,charges,charge]
  omega

open Filter

theorem cumulative (xs : ℕ → V)
    (hb : ∀ᶠ i in atTop, scale * potential (xs (i+1)) ≤
       cost (mixedCount (xs i)) * potential (xs i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, (potential (xs n):ℝ) * ratio^(lower xs n)
        ≤ C * ratio^(upper xs n) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 hb
  have hr := ratio_pos
  let C := (potential (xs M):ℝ) * ratio^(lower xs M)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,eventually_atTop.2 ⟨M,?_⟩⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact le_mul_of_one_le_right hC (one_le_pow₀ ratio_gt.le)
  | succ n hn ih =>
    have h := scaled_bound _ _ _ (mixedCount_le (xs n)) (hM n hn)
    rw [lower_succ,upper_succ,pow_add ratio (lower xs n) _,pow_add ratio (upper xs n) _]
    calc
      _ = ((potential (xs (n+1)):ℝ) * ratio^(15809 + 4324*pair (mixedCount (xs n)))) *
          ratio^(lower xs n) := by ac_rfl
      _ ≤ ((potential (xs n):ℝ) * ratio^(25000*mixedCount (xs n))) * ratio^(lower xs n) :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = ((potential (xs n):ℝ) * ratio^(lower xs n)) * ratio^(25000*mixedCount (xs n)) :=
        by ac_rfl
      _ ≤ (C * ratio^(upper xs n)) * ratio^(25000*mixedCount (xs n)) :=
        mul_le_mul_of_nonneg_right ih (by positivity)
      _ = _ := by rw [mul_assoc]

lemma potential_ge (x : V) : x.1+x.2 ≤ potential x := by
  refine le_trans ?_ (row_le x (rows (residue x))).1
  unfold rows
  split_ifs <;> simp only [dot] <;> omega

theorem frequency (start : V) (hs : 0<start.1) (ht : 0<start.2)
    (hn : ¬PairEventuallyPeriodic start) {time k : ℕ → ℕ} (hc : ActualSegments start time k)
    (K : ℕ) :
    ∀ᶠ n in atTop, 15809*n + 4324*doubles (samples start time) n + K <
        25000*charges (samples start time) n := by
  let xs := samples start time
  obtain ⟨C,hC,hb⟩ := cumulative xs (eventual_bound start hs ht hn hc)
  have hr := ratio_pos
  have htime := (sample_strict hc).tendsto_atTop
  have hxs : Tendsto (fun n => (xs n).1 + (xs n).2) atTop atTop :=
    (escape hn).comp htime
  obtain ⟨B,hB⟩ := exists_nat_gt (C * ratio^K)
  filter_upwards [hb,hxs.eventually (eventually_ge_atTop B)] with n h1 h2
  have hp : C*ratio^K < (potential (xs n):ℝ) := by
    apply lt_of_lt_of_le hB
    exact_mod_cast h2.trans (potential_ge _)
  change lower xs n + K < upper xs n
  by_contra! he
  have h3 := pow_le_pow_right₀ ratio_gt.le he
  have h4 := h1.trans (mul_le_mul_of_nonneg_left h3 hC)
  rw [add_comm,pow_add,← mul_assoc] at h4
  exact not_le_of_gt (mul_lt_mul_of_pos_right hp (show 0<ratio^(lower xs n) by positivity)) h4

/-- The exact mixed-sum counts in all long prefixes of actual runs.
For every fixed K the displayed difference eventually exceeds K. -/
theorem nonperiodic_frequency (start : V) (hs : 0<start.1) (ht : 0<start.2)
    (hn : ¬PairEventuallyPeriodic start) :
    ∃ time k : ℕ → ℕ, ActualSegments start time k ∧
      ∀ K : ℕ, ∀ᶠ n in atTop, 15809*n + 4324*doubles (samples start time) n + K <
        25000*charges (samples start time) n := by
  obtain ⟨time,k,hc⟩ := nonperiodic_actual_segments start hs ht hn
  exact ⟨time,k,hc,frequency start hs ht hn hc⟩

#print axioms slope
#print axioms rate_bound
#print axioms cumulative
#print axioms frequency
#print axioms nonperiodic_frequency

end SubprimeIndependent.Envelope
