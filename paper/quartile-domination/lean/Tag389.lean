import Model389
open Finset SimpleGraph
namespace WoW389
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
def rate (t : ℕ) : ℝ := t / 50
def ltTwo (t : ℕ) (d : ℕ) : ℝ :=
  rate t ^ d + d * (1 - rate t) * rate t ^ (d-1)
def hits (t : ℕ) (A : Finset V) (x : World V) :=
  (A.filter fun v => t ≤ (x v).val).card

theorem ind_sum {ι : Type} (A : Finset ι) (p : ι → Prop) [DecidablePred p] :
    ∑ i ∈ A, ind (p i) = ((A.filter p).card : ℝ) := by
  rw [card_filter]
  simp [ind]

theorem below (t : ℕ) (ht : t ≤ 50) :
    (∑ c : Tag, ind (c.val < t))/50 = rate t := by
  rw [ind_sum]
  have hc : (univ.filter fun c : Tag => c.val < t).card = t := by
    apply Eq.trans _ (card_range t)
    refine card_bij (fun c _ => c.val) ?_ ?_ ?_
    · intro a ha
      exact mem_range.mpr (mem_filter.mp ha).2
    · intro a _ b _ he
      exact Fin.ext he
    · intro b hb
      have hh := mem_range.mp hb
      exact ⟨⟨b,lt_of_lt_of_le hh ht⟩,mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩
  rw [hc]
  rfl

theorem above (t : ℕ) (ht : t ≤ 50) :
    (∑ c : Tag, ind (t ≤ c.val))/50 = 1-rate t := by
  have hh : ∀ c : Tag, ind (t ≤ c.val) = 1-ind (c.val < t) := by
    intro c
    by_cases h : c.val < t
    · simp [ind,h,not_le.mpr h]
    · simp [ind,h,le_of_not_gt h]
  simp_rw [hh]
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]
  have z := below t ht
  push_cast
  linarith

theorem single_tag (a : Tag) : (∑ c : Tag, ind (c = a))/50 = 1/50 := by
  simp [ind]

omit [Fintype V] in
theorem hits_skip {A : Finset V} {u : V} (h : u ∉ A) (t : ℕ) (x : World V) (a : Tag) :
    hits t A (Function.update x u a) = hits t A x := by
  unfold hits
  congr 1
  exact filter_congr fun v hv => by rw [Function.update_of_ne (show v ≠ u from fun e => h (e ▸ hv))]

omit [Fintype V] in
theorem hits_ins {A : Finset V} {u : V} (h : u ∉ A) (t : ℕ) (x : World V) :
    hits t (insert u A) x = if (x u).val < t then hits t A x else hits t A x+1 := by
  unfold hits
  rw [filter_insert]
  by_cases hu : (x u).val < t
  · simp [hu,not_le.mpr hu]
  · simp [hu,le_of_not_gt hu,h]

theorem avg_below (u : V) (t : ℕ) (ht : t ≤ 50) (f : World V → ℝ)
    (h : ∀ x c, f (Function.update x u c) = f x) :
    avg (fun x => ind ((x u).val < t) * f x) = rate t * avg f :=
  (avg_isolate u f (fun c => ind (c.val < t)) h).trans (by rw [below t ht])

theorem avg_above (u : V) (t : ℕ) (ht : t ≤ 50) (f : World V → ℝ)
    (h : ∀ x c, f (Function.update x u c) = f x) :
    avg (fun x => ind (t ≤ (x u).val) * f x) = (1-rate t) * avg f :=
  (avg_isolate u f (fun c => ind (t ≤ c.val)) h).trans (by rw [above t ht])

theorem avg_zero (t : ℕ) (ht : t ≤ 50) (A : Finset V) :
    avg (fun x => ind (hits t A x = 0)) = rate t ^ A.card := by
  induction A using Finset.induction_on with
  | empty => simp [hits,ind,avg_const]
  | @insert u A hu ih =>
    have eq : ∀ x : World V, ind (hits t (insert u A) x = 0) =
        ind ((x u).val < t) * ind (hits t A x = 0) := by
      intro x
      rw [hits_ins hu]
      by_cases e : (x u).val < t <;> simp [ind,e]
    simp_rw [eq]
    rw [avg_below u t ht (fun x => ind (hits t A x = 0)) (by
      intro x c; simp only [hits_skip hu]),ih,card_insert_of_notMem hu,pow_succ,mul_comm]

theorem avg_ltTwo (t : ℕ) (ht : t ≤ 50) (A : Finset V) :
    avg (fun x => ind (hits t A x < 2)) = ltTwo t A.card := by
  induction A using Finset.induction_on with
  | empty => simp [hits,ind,avg_const,ltTwo]
  | @insert u A hu ih =>
    have eq : ∀ x : World V, ind (hits t (insert u A) x < 2) =
        ind ((x u).val < t) * ind (hits t A x < 2) +
        ind (t ≤ (x u).val) * ind (hits t A x = 0) := by
      intro x
      rw [hits_ins hu]
      by_cases e : (x u).val < t
      · simp [e,not_le.mpr e,ind]
      · have hi : hits t A x + 1 < 2 ↔ hits t A x = 0 := by omega
        simp [ind,e,le_of_not_gt e,hi]
    simp_rw [eq]
    rw [avg_add,avg_below u t ht (fun x => ind (hits t A x < 2)) (by
      intro x c; simp only [hits_skip hu]),avg_above u t ht (fun x => ind (hits t A x = 0)) (by
      intro x c; simp only [hits_skip hu]),ih,avg_zero t ht,card_insert_of_notMem hu]
    unfold ltTwo
    cases A.card with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]; ring

end
end WoW389
#print axioms WoW389.avg_ltTwo
