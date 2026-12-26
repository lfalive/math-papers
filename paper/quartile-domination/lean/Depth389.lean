import Mass389

/-! Power-distributed priorities and one-row success probability. -/
open Finset
namespace WoW389.Pri
noncomputable section
variable {U : Type} [Fintype U] [DecidableEq U] {N : ℕ}

def level (N t : ℕ) : ℝ := (t:ℝ)/N
def top (t : Fin N) : ℝ := level N (t.val+1)
def step (N h t : ℕ) : ℝ := level N (t+1)^(h+1) - level N t^(h+1)

theorem level_nn (n t : ℕ) : 0 ≤ level n t := by unfold level; positivity

theorem step_nn (n h t : ℕ) : 0 ≤ step n h t := by
  apply sub_nonneg.mpr
  refine pow_le_pow_left₀ (level_nn _ _) ?_ _
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ t) (Nat.cast_nonneg _)

theorem step_sum (n h r : ℕ) :
    ∑ i ∈ range r, step n h i = level n r ^ (h+1) := by
  unfold step
  rw [sum_range_sub (fun i => level n i ^ (h+1))]
  simp [level]

def depth (H : U → ℕ) (N : ℕ) [NeZero N] : Law U N where
  w u t := step N (H u) t.val
  nn u t := step_nn N (H u) t.val
  total u := by
    rw [Fin.sum_univ_eq_sum_range (step N (H u)),step_sum]
    simp [level,NeZero.ne N]

theorem top_mem (t : Fin N) : 0 ≤ top t ∧ top t ≤ 1 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from Nat.zero_lt_of_lt t.isLt)
  exact ⟨level_nn _ _,(div_le_one hn).mpr (by exact_mod_cast t.isLt)⟩

variable [NeZero N] (H : U → ℕ)

omit [Fintype U] [DecidableEq U] in
theorem cdf (t : Fin N) (u : U) :
    ∑ c, (depth H N).w u c * ind (c ≤ t) = top t ^ (H u + 1) := by
  simp only [ind,mul_ite,mul_one,mul_zero,← sum_filter]
  rw [top,← step_sum N (H u) (t.val+1)]
  refine sum_bij (fun c _ => c.val) ?_ ?_ ?_ ?_
  · exact fun c hc => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hc).2)
  · exact fun _ _ _ _ h => Fin.ext h
  · intro i hi
    have h := Nat.le_of_lt_succ (mem_range.mp hi)
    exact ⟨⟨i,h.trans_lt t.isLt⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  · exact fun _ _ => rfl

omit [Fintype U] [DecidableEq U] in
theorem cdf' (t : Fin N) (u : U) :
    ∑ c, (depth H N).w u c * ind (t < c) = 1 - top t ^ (H u + 1) := by
  simp_rw [← not_le (a := _) (b := t),ind_neg,mul_sub,mul_one]
  rw [sum_sub_distrib,Law.total,cdf]

def hits (t : Fin N) (A : Finset U) (x : Draw U N) := (A.filter fun v => t < x v).card

omit [Fintype U] [NeZero N] in
theorem hits_skip {A : Finset U} {u : U} (h : u ∉ A) (t : Fin N) (x : Draw U N) (a : Fin N) :
    hits t A (Function.update x u a) = hits t A x := by
  unfold hits
  congr 1
  exact filter_congr fun v hv => by rw [Function.update_of_ne (show v ≠ u from fun e => h (e ▸ hv))]

omit [Fintype U] [NeZero N] in
theorem hits_ins {A : Finset U} {u : U} (h : u ∉ A) (t : Fin N) (x : Draw U N) :
    hits t (insert u A) x = if x u ≤ t then hits t A x else hits t A x+1 := by
  unfold hits
  rw [filter_insert]
  by_cases hu : x u ≤ t
  · simp [hu,not_lt.mpr hu]
  · simp [hu,lt_of_not_ge hu,h]

omit [Fintype U] [DecidableEq U] [NeZero N] in
theorem hits_mono (A : Finset U) (t : Fin N) : Monotone (hits t A) := by
  intro x y h
  apply card_le_card
  intro v hv
  obtain ⟨ha,hb⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨ha,lt_of_lt_of_le hb (h v)⟩

theorem av_below (u : U) (t : Fin N) (f : Draw U N → ℝ)
    (h : ∀ x c, f (Function.update x u c) = f x) :
    (depth H N).av (fun x => ind (x u ≤ t) * f x) =
      top t ^ (H u + 1) * (depth H N).av f :=
  ((depth H N).isolate u f (fun c => ind (c ≤ t)) h).trans (by rw [cdf])

theorem av_above (u : U) (t : Fin N) (f : Draw U N → ℝ)
    (h : ∀ x c, f (Function.update x u c) = f x) :
    (depth H N).av (fun x => ind (t < x u) * f x) =
      (1 - top t ^ (H u + 1)) * (depth H N).av f :=
  ((depth H N).isolate u f (fun c => ind (t < c)) h).trans (by rw [cdf'])

def two (x : ℝ) (l : ℕ) : ℝ := x ^ l + l * (1-x) * x ^ (l-1)

theorem two_step (x : ℝ) (l : ℕ) : two x (l+1) = x * two x l + (1-x)*x^l := by
  unfold two
  cases l with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]; ring

theorem two_mem {x : ℝ} (ha : 0 ≤ x) (hb : x ≤ 1) (l : ℕ) :
    x^l ≤ two x l ∧ two x l ≤ 1 := by
  have hc : 0 ≤ 1-x := sub_nonneg.mpr hb
  constructor
  · unfold two
    exact le_add_of_nonneg_right (by positivity)
  · induction l with
    | zero => simp [two]
    | succ l ih =>
      rw [two_step]
      have := mul_le_mul_of_nonneg_left ih ha
      have := mul_le_mul_of_nonneg_left (pow_le_one₀ ha hb (n := l)) hc
      linarith

theorem av_zero (t : Fin N) (A : Finset U) (h : ∀ u ∈ A, 1 ≤ H u) :
    (depth H N).av (fun x => ind (hits t A x = 0)) ≤ (top t ^ 2) ^ A.card := by
  induction A using Finset.induction_on with
  | empty => simp [hits,ind,Law.av_const]
  | @insert u A hu ih =>
    have eq : ∀ x : Draw U N, ind (hits t (insert u A) x = 0) =
        ind (x u ≤ t) * ind (hits t A x = 0) := by
      intro x
      rw [hits_ins hu]
      by_cases e : x u ≤ t <;> simp [ind,e]
    simp_rw [eq]
    rw [av_below H u t (fun x => ind (hits t A x = 0)) (by
      intro x c; simp only [hits_skip hu]),card_insert_of_notMem hu,pow_succ' (top t ^ 2) A.card]
    obtain ⟨ha,hb⟩ := top_mem t
    exact mul_le_mul (pow_le_pow_of_le_one ha hb (Nat.succ_le_succ (h u (by simp))))
      (ih fun v hv => h v (mem_insert_of_mem hv)) (Law.av_nn _ fun _ => ind_nn _) (sq_nonneg _)

theorem av_two (t : Fin N) (A : Finset U) (h : ∀ u ∈ A, 1 ≤ H u) :
    (depth H N).av (fun x => ind (hits t A x < 2)) ≤ two (top t ^ 2) A.card := by
  induction A using Finset.induction_on with
  | empty => simp [hits,ind,Law.av_const,two]
  | @insert u A hu ih =>
    have eq : ∀ x : Draw U N, ind (hits t (insert u A) x < 2) =
        ind (x u ≤ t) * ind (hits t A x < 2) + ind (t < x u) * ind (hits t A x = 0) := by
      intro x
      rw [hits_ins hu]
      by_cases e : x u ≤ t
      · simp [e,not_lt.mpr e,ind]
      · have hi : hits t A x + 1 < 2 ↔ hits t A x = 0 := by omega
        simp [ind,e,lt_of_not_ge e,hi]
    simp_rw [eq]
    rw [Law.av_add,av_below H u t (fun x => ind (hits t A x < 2)) (by
      intro x c; simp only [hits_skip hu]),av_above H u t (fun x => ind (hits t A x = 0)) (by
      intro x c; simp only [hits_skip hu]),card_insert_of_notMem hu,two_step]
    obtain ⟨ha,hb⟩ := top_mem t
    have h' : ∀ v ∈ A, 1 ≤ H v := fun v hv => h v (mem_insert_of_mem hv)
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih h') (pow_nonneg ha _))
      (mul_le_mul_of_nonneg_left (av_zero H t A h')
        (sub_nonneg.mpr (pow_le_one₀ ha hb)))).trans ?_
    have hp : top t ^ (H u + 1) ≤ top t ^ 2 := pow_le_pow_of_le_one ha hb (Nat.succ_le_succ (h u (by simp)))
    have hx := (two_mem (sq_nonneg (top t)) (pow_le_one₀ ha hb) A.card).1
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hx)]

def gain (s l : ℕ) (x : ℝ) : ℝ := 1 - x^s * two (x^2) l

theorem gain_nn (s l : ℕ) {x : ℝ} (ha : 0 ≤ x) (hb : x ≤ 1) : 0 ≤ gain s l x := by
  apply sub_nonneg.mpr
  refine (mul_le_mul_of_nonneg_left (two_mem (sq_nonneg x) (pow_le_one₀ ha hb) l).2
    (pow_nonneg ha s)).trans ?_
  rw [mul_one]
  exact pow_le_one₀ ha hb

theorem av_fail (t : Fin N) (A B : Finset U) (d : U → ℕ)
    (hA : ∀ u ∈ A, d u ≤ H u + 1) (hB : ∀ u ∈ B, 1 ≤ H u) (hd : Disjoint A B) :
    (depth H N).av (fun x => ind (hits t A x = 0 ∧ hits t B x < 2)) ≤
      top t ^ (∑ u ∈ A, d u) * two (top t ^ 2) B.card := by
  induction A using Finset.induction_on with
  | empty => simpa [hits] using av_two H t B hB
  | @insert u A hu ih =>
    obtain ⟨hb,hab⟩ := disjoint_insert_left.mp hd
    have eq : ∀ x : Draw U N, ind (hits t (insert u A) x = 0 ∧ hits t B x < 2) =
        ind (x u ≤ t) * ind (hits t A x = 0 ∧ hits t B x < 2) := by
      intro x
      rw [hits_ins hu,← ind_mul]
      apply ind_congr
      split <;> simp_all only [true_and, false_and, Nat.succ_ne_zero]
    simp_rw [eq]
    rw [av_below H u t (fun x => ind (hits t A x = 0 ∧ hits t B x < 2)) (by
      intro x c; simp only [hits_skip hu,hits_skip hb]),sum_insert hu,pow_add (top t) (d u),mul_assoc]
    obtain ⟨ha,he⟩ := top_mem t
    exact mul_le_mul (pow_le_pow_of_le_one ha he (hA u (by simp)))
      (ih (fun v hv => hA v (mem_insert_of_mem hv)) hab)
      (Law.av_nn _ fun _ => ind_nn _) (pow_nonneg ha _)

theorem av_gain (t : Fin N) (A B : Finset U) (d : U → ℕ)
    (hA : ∀ u ∈ A, d u ≤ H u + 1) (hB : ∀ u ∈ B, 1 ≤ H u) (hd : Disjoint A B) :
    gain (∑ u ∈ A, d u) B.card (top t) ≤
      (depth H N).av (fun x => ind (1 ≤ hits t A x ∨ 2 ≤ hits t B x)) := by
  have e : ∀ x : Draw U N, ind (1 ≤ hits t A x ∨ 2 ≤ hits t B x) =
      1 - ind (hits t A x = 0 ∧ hits t B x < 2) := by
    intro x
    rw [← ind_neg]
    apply ind_congr
    omega
  simp_rw [e]
  rw [Law.av_sub,Law.av_const]
  exact sub_le_sub_left (av_fail H t A B d hA hB hd) _

#print axioms av_gain
end
end WoW389.Pri
