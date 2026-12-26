import Lift389

/-! The gain for a single designated neighbour. The early threshold can
vary, but the initial selected set always uses label 574 out of 700. -/
open Finset SimpleGraph
namespace WoW389.Grid
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def credit (d : ℕ) : ℝ := 1 - 2*(min 23 d:ℕ)/69

theorem credit_mem (d : ℕ) : 0 ≤ credit d ∧ credit d ≤ 1 := by
  have h : ((min 23 d:ℕ):ℝ) ≤ 23 := by exact_mod_cast min_le_left 23 d
  have h' : (0:ℝ) ≤ (min 23 d:ℕ) := by positivity
  unfold credit
  constructor <;> linarith

structure Bonus (t d : ℕ) (b : ℝ) : Prop where
  lo : 0 ≤ b
  paid : b ≤ credit d
  good : b * (1-rate 574 ^ (d-1)) ≤ 1-ltTwo t (d-1)

def boosted (t d : ℕ) (b : ℝ) := nearProb t d + rate t * b * rate 574 ^ (d-1)

def regular (t : ℕ) (u a : V) (x : World V) : Prop :=
  own G t u x ∧ ∀ v ∈ (highN G u).erase a, passes G t u v x
instance (t : ℕ) (u a : V) (x : World V) : Decidable (regular G t u a x) := by
  unfold regular; infer_instance

def eligible (t : ℕ) (u a : V) (x : World V) : Prop :=
  regular G t u a x ∧
    (passes G t u a x ∨ hits 574 ((G.neighborFinset a).erase u) x = 0)
instance (t : ℕ) (u a : V) (x : World V) : Decidable (eligible G t u a x) := by
  unfold eligible; infer_instance

def income (t : ℕ) (u a : V) (x : World V) : ℝ :=
  if eligible G t u a x then (if passes G t u a x then 1 else credit (G.degree a)) else 0

theorem income_nn (t : ℕ) (u a : V) (x : World V) : 0 ≤ income G t u a x := by
  unfold income
  split_ifs
  · norm_num
  · exact (credit_mem _).1
  · exact le_rfl

theorem income_le (t : ℕ) (u a : V) (x : World V) :
    income G t u a x ≤ ind (eligible G t u a x) := by
  unfold income ind
  split_ifs
  · exact le_rfl
  · exact (credit_mem _).2
  · exact le_rfl

theorem stable (t : ℕ) (u a : V) (ha : a ∈ highN G u) (x : World V) (c : Tag) :
    income G t u a (Function.update x u c) = income G t u a x := by
  have h : u ∉ G.neighborFinset u := by simp
  have pas : ∀ v ∈ highN G u, passes G t u v (Function.update x u c) ↔ passes G t u v x := by
    intro v hv
    have he : v ≠ u := fun e => h (e ▸ (mem_filter.mp hv).1)
    unfold passes
    rw [Function.update_of_ne he,hits_skip (notMem_erase _ _)]
  have reg : regular G t u a (Function.update x u c) ↔ regular G t u a x := by
    unfold regular own
    rw [hits_skip h]
    exact and_congr_right fun _ => forall_congr' fun v => forall_congr' fun hv =>
      pas v (mem_erase.mp hv).2
  simp only [income,eligible,reg,pas a ha,hits_skip (notMem_erase _ _)]

theorem income_eq {t : ℕ} (ht : 574 ≤ t) (u a : V) (x : World V) :
    income G t u a x = ind (regular G t u a x) *
      award 574 t ((G.neighborFinset a).erase u) a (credit (G.degree a)) x := by
  let A := (G.neighborFinset a).erase u
  have hle : hits t A x ≤ hits 574 A x := card_le_card fun i hi =>
    mem_filter.mpr ⟨(mem_filter.mp hi).1,ht.trans (mem_filter.mp hi).2⟩
  by_cases hr : regular G t u a x
  · by_cases he : (x a).val < t
    · by_cases hz : hits 574 A x = 0
      · have hno : ¬2 ≤ hits t A x := by omega
        simp only [income,eligible,passes,hr,not_le.mpr he,award,he,blank,passed]
        simp [A] at hz hno
        simp [hz,hno]
      · by_cases hx : 2 ≤ hits t A x
        · simp [A] at hz hx
          simp [income,eligible,passes,hr,award,he,blank,passed,hz,hx]
        · simp [A] at hz hx
          simp [income,eligible,passes,hr,award,he,blank,passed,hz,hx,not_le.mpr he]
    · simp [income,eligible,passes,hr,award,he,le_of_not_gt he]
  · simp [income,eligible,hr]

theorem passes_mono (t : ℕ) (u v : V) : Monotone (passes G t u v) := by
  intro x y h
  exact fun hx => Or.imp (fun h' => le_trans h' (h v))
    (fun h' => le_trans h' (hits_mono _ _ h)) hx

omit [DecidableEq V] in
theorem own_mono (t : ℕ) (u : V) : Monotone (own G t u) := by
  intro x y h
  exact fun hx => Or.imp id (fun h' => le_trans h' (hits_mono _ _ h)) hx

theorem regular_mono (t : ℕ) (u a : V) : Monotone (regular G t u a) :=
  fun _ _ h hx => ⟨own_mono G t u h hx.1,fun v hv => passes_mono G t u v h (hx.2 v hv)⟩

def ordinary (t : ℕ) (u a : V) :=
  selfProb t (G.degree u) * ∏ v ∈ (highN G u).erase a, nearProb t (G.degree v)

set_option maxHeartbeats 600000 in
theorem regular_bound (t : ℕ) (ht : t ≤ 700) (u a : V) :
    ordinary G t u a ≤ avg (fun x => ind (regular G t u a x)) := by
  let J := (highN G u).erase a
  have ha := assoc_many J (passes G t u) (fun v _ => passes_mono G t u v)
  have hp : (∏ v ∈ J, nearProb t (G.degree v)) =
      ∏ v ∈ J, avg (fun x => ind (passes G t u v x)) :=
    prod_congr rfl fun v hv => (avg_passes G u v (mem_erase.mp hv).2 t ht).symm
  let F : World V → ℝ := fun x => ind (own G t u x)
  let H : World V → ℝ := fun x => ind (∀ v ∈ J, passes G t u v x)
  have hf : ∀ x, 0 ≤ F x := fun _ => ind_nn _
  have hh : ∀ x, 0 ≤ H x := fun _ => ind_nn _
  have e : (fun x => ind (regular G t u a x)) = (fun x => F x * H x) := by
    funext x
    exact ind_mul (own G t u x) (∀ v ∈ J,passes G t u v x)
  unfold ordinary
  rw [← avg_own G u t ht,e]
  change avg F * (∏ v ∈ J, _) ≤ _
  rw [hp]
  refine (mul_le_mul_of_nonneg_left ha (avg_nonneg hf)).trans ?_
  have swap : ∀ (C D : World V → ℝ), (∀ x, C x = D x) → avg C = avg D :=
    fun _ _ h => congrArg avg (funext h)
  refine le_trans (b := avg F * avg H) ?_ (assoc_avg hf hh ?_ ?_)
  · refine le_of_eq (congrArg (avg F * ·) (swap _ _ ?_))
    intro x
    unfold H ind
    split_ifs <;> rfl
  · exact fun _ _ h => ind_le (own_mono G t u h)
  · exact fun _ _ h => ind_le fun hx v hv => passes_mono G t u v h (hx v hv)

theorem exception_bound {t : ℕ} (ht : 574 ≤ t) (hu : t ≤ 700) (u a : V)
    (ha : a ∈ highN G u) {b : ℝ} (hb : Bonus t (G.degree a) b) :
    boosted t (G.degree a) b * ordinary G t u a ≤ avg (income G t u a) := by
  let A := (G.neighborFinset a).erase u
  have he : u ∈ G.neighborFinset a := (G.mem_neighborFinset _ _).mpr
    ((G.mem_neighborFinset _ _).mp (mem_filter.mp ha).1).symm
  have hc : A.card = G.degree a - 1 := by unfold A; rw [card_erase_of_mem he,card_neighborFinset_eq_degree]
  have hd : 3 ≤ G.degree a := (mem_filter.mp ha).2
  have h1 := award_lower 574 t (by decide) (by decide) ht hu A (by omega)
    (v := a) (by simp [A]) (f := fun x => ind (regular G t u a x))
    (fun _ => ind_nn _) (fun _ _ h => ind_le (regular_mono G _ _ _ h))
    hb.paid (by rw [hc]; exact hb.good) (blank_cap _ _ ht hu _ (hb.paid.trans (credit_mem _).2))
  rw [hc] at h1
  have e : income G t u a = _ := funext (income_eq G ht u a)
  rw [e]
  have hn : 0 ≤ boosted t (G.degree a) b := add_nonneg (near_mem hu _).1
    (mul_nonneg (mul_nonneg (rate_mem hu).1 hb.lo) (pow_nonneg (rate_mem (by decide)).1 _))
  refine (mul_le_mul_of_nonneg_left (regular_bound G t hu u a) hn).trans ?_
  rw [boosted,nearProb,ite_eq_left hd]
  exact h1

#print axioms exception_bound
end
end WoW389.Grid
