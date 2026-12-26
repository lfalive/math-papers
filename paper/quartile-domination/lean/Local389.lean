import Tag389
open Finset SimpleGraph
namespace WoW389
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
theorem ind_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : ind p = ind q := by
  simp only [ind,h]

omit [Fintype V] [DecidableEq V] in
theorem hits_mono (A : Finset V) (t : ℕ) : Monotone (hits t A) := by
  intro x y h
  apply card_le_card
  intro v hv
  obtain ⟨ha,hb⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨ha,le_trans hb (h v)⟩

theorem avg_not (p : World V → Prop) [DecidablePred p] :
    avg (fun x => ind (¬p x)) = 1 - avg (fun x => ind (p x)) := by
  simp_rw [ind_neg]
  rw [avg_sub,avg_const]

theorem assoc_many {ι : Type} (s : Finset ι) (p : ι → World V → Prop)
    [∀ i, DecidablePred (p i)] (h : ∀ i ∈ s, Monotone (p i)) :
    ∏ i ∈ s, avg (fun x => ind (p i x)) ≤ avg (fun x => ind (∀ i ∈ s, p i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ind,avg_const]
  | @insert a s ha ih =>
    have he : ∀ x, ind (∀ i ∈ insert a s, p i x) =
        ind (p a x) * ind (∀ i ∈ s, p i x) := by
      intro x
      simp only [forall_mem_insert, ind_mul]
    have hm : ∀ i ∈ s, Monotone (p i) := fun i hi => h i (mem_insert_of_mem hi)
    rw [prod_insert ha]
    simp_rw [he]
    refine (mul_le_mul_of_nonneg_left (ih hm) (avg_nonneg fun _ => ind_nn _)).trans ?_
    apply assoc_avg (fun _ => ind_nn _) (fun _ => ind_nn _)
    · exact fun _ _ hxy => ind_le (h a (mem_insert_self _ _) hxy)
    · exact fun _ _ hxy => ind_le (fun hx i hi => hm i hi hxy (hx i hi))

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def highN (u : V) : Finset V := (G.neighborFinset u).filter fun v => 3 ≤ G.degree v

def passes (t : ℕ) (u v : V) (x : World V) : Prop :=
  t ≤ (x v).val ∨ 2 ≤ hits t ((G.neighborFinset v).erase u) x
instance (t : ℕ) (u v : V) (x : World V) : Decidable (passes G t u v x) := by
  unfold passes; infer_instance

def own (t : ℕ) (u : V) (x : World V) : Prop :=
  G.degree u ≤ 2 ∨ 2 ≤ hits t (G.neighborFinset u) x
instance (t : ℕ) (u : V) (x : World V) : Decidable (own G t u x) := by
  unfold own; infer_instance

def permit (t : ℕ) (u : V) (x : World V) : Prop :=
  own G t u x ∧ ∀ v ∈ highN G u, passes G t u v x
instance (t : ℕ) (u : V) (x : World V) : Decidable (permit G t u x) := by
  unfold permit; infer_instance

def selfProb (t d : ℕ) : ℝ := if 3 ≤ d then 1-ltTwo t d else 1
def nearProb (t d : ℕ) : ℝ := if 3 ≤ d then 1-rate t * ltTwo t (d-1) else 1
def score (t : ℕ) (u : V) : ℝ :=
  selfProb t (G.degree u) * ∏ v ∈ highN G u, nearProb t (G.degree v)

theorem avg_own (u : V) (t : ℕ) (ht : t ≤ 50) :
    avg (fun x => ind (own G t u x)) = selfProb t (G.degree u) := by
  by_cases hu : 3 ≤ G.degree u
  · have e : ∀ x, ind (own G t u x) = 1-ind (hits t (G.neighborFinset u) x < 2) := by
      intro x
      rw [← ind_neg]; apply ind_congr; unfold own; omega
    simp_rw [e]
    rw [avg_sub,avg_const,avg_ltTwo t ht,card_neighborFinset_eq_degree]
    simp [selfProb,hu]
  · simp [own,show G.degree u ≤ 2 by omega,ind,avg_const,selfProb,hu]

theorem avg_passes (u v : V) (hv : v ∈ highN G u) (t : ℕ) (ht : t ≤ 50) :
    avg (fun x => ind (passes G t u v x)) = nearProb t (G.degree v) := by
  obtain ⟨hu,hd⟩ := mem_filter.mp hv
  have h' : u ∈ G.neighborFinset v := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hu).symm
  let A := (G.neighborFinset v).erase u
  have hv' : v ∉ A := by simp [A]
  have eq : ∀ x, ind (passes G t u v x) =
      1-ind ((x v).val < t)*ind (hits t A x < 2) := by
    intro x
    rw [← ind_mul,← ind_neg]
    apply ind_congr; unfold passes A; omega
  simp_rw [eq]
  rw [avg_sub,avg_const,avg_below v t ht (fun x => ind (hits t A x < 2)) (by
    intro x c; simp only [hits_skip hv']),avg_ltTwo t ht]
  simp only [nearProb,hd,↓reduceIte,A,card_erase_of_mem h',card_neighborFinset_eq_degree]

set_option maxHeartbeats 400000 in
theorem avg_permit (t : ℕ) (ht : t ≤ 50) (u : V) :
    score G t u ≤ avg (fun x => ind (permit G t u x)) := by
  have hm : ∀ v ∈ highN G u, Monotone (passes G t u v) := by
    intro v _ x y h
    exact fun hx => Or.imp (fun h' => le_trans h' (h v))
      (fun h' => le_trans h' (hits_mono _ _ h)) hx
  have ha := assoc_many (highN G u) (passes G t u) hm
  have hp : (∏ v ∈ highN G u, nearProb t (G.degree v)) =
      ∏ v ∈ highN G u, avg (fun x => ind (passes G t u v x)) :=
    prod_congr rfl fun v hv => (avg_passes G u v hv t ht).symm
  let F : World V → ℝ := fun x => ind (own G t u x)
  let B : World V → ℝ := fun x => ind (∀ v ∈ highN G u, passes G t u v x)
  have hf : ∀ x, 0 ≤ F x := fun _ => ind_nn _
  have hb : ∀ x, 0 ≤ B x := fun _ => ind_nn _
  have e : (fun x => ind (permit G t u x)) = (fun x => F x * B x) := by
    funext x
    exact ind_mul (own G t u x) (∀ v ∈ highN G u, passes G t u v x)
  unfold score
  rw [hp,← avg_own G u t ht,e]
  refine (mul_le_mul_of_nonneg_left ha (avg_nonneg hf)).trans ?_
  have swap : ∀ (C D : World V → ℝ), (∀ x, C x = D x) → avg C = avg D :=
    fun _ _ h => congrArg avg (funext h)
  refine le_trans (b := avg F * avg B) ?_ (assoc_avg hf hb ?_ ?_)
  · refine le_of_eq (congrArg (avg F * ·) (swap _ _ ?_))
    intro x
    unfold B
    unfold ind
    split_ifs <;> rfl
  · intro x y hxy
    exact ind_le (fun hx => Or.imp id (fun h' => le_trans h' (hits_mono _ _ hxy)) hx)
  · intro x y hxy
    exact ind_le fun hx v hv => hm v hv hxy (hx v hv)

theorem permit_update (t : ℕ) (u : V) (x : World V) (c : Tag) :
    ind (permit G t u (Function.update x u c)) = ind (permit G t u x) := by
  have h₁ : u ∉ G.neighborFinset u := by simp
  have h₂ : ∀ v ∈ highN G u, v ≠ u := by
    intro v hv he
    exact h₁ (he ▸ (mem_filter.mp hv).1)
  have e : ∀ v ∈ highN G u, passes G t u v (Function.update x u c) ↔ passes G t u v x := by
    intro v hv
    unfold passes
    rw [Function.update_of_ne (h₂ v hv),hits_skip (notMem_erase _ _)]
  have e' : permit G t u (Function.update x u c) ↔ permit G t u x := by
    unfold permit own
    rw [hits_skip h₁]
    exact and_congr_right fun _ => forall_congr' fun v => forall_congr' fun hv => e v hv
  simp only [e']
end
end WoW389
#print axioms WoW389.avg_permit
