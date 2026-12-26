import Scale389

/-! A 700-label refinement of the original finite model.
The core expectation lemmas follow Model389, Tag389, Local389, Budget389,
Factors389 and Mean389, with the common denominator changed from 50 to 700.
The original 50-label grid remains available to the older theorems. -/
open Finset SimpleGraph
namespace WoW389.Grid
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
abbrev Tag := Fin 700
abbrev World (V : Type) := V → Tag
noncomputable def avg (f : World V → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card (World V) : ℝ)
theorem worlds_pos : 0 < (Fintype.card (World V) : ℝ) := by
  have : 0 < Fintype.card (World V) := Fintype.card_pos
  exact_mod_cast this

theorem avg_const (c : ℝ) : avg (fun _ : World V => c) = c := by
  have h := worlds_pos (V := V)
  simp [avg]

theorem avg_mono {f g : World V → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (worlds_pos (V := V)).le

theorem avg_nonneg {f : World V → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f := by
  simpa only [avg_const] using avg_mono (f := fun _ => 0) h

theorem avg_add (f g : World V → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg,sum_add_distrib,add_div]

theorem avg_sub (f g : World V → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg,sum_sub_distrib,sub_div]

theorem avg_sum {ι : Type} (s : Finset ι) (f : ι → World V → ℝ) :
    avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg (f i) := by
  unfold avg
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

theorem assoc_avg {f g : World V → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (h1 : Monotone f) (h2 : Monotone g) :
    avg f * avg g ≤ avg (fun x => f x * g x) := by
  have s := fkg (μ := fun _ : World V => (1:ℝ)) (f := f) (g := g)
    (fun _ => by simp) hf hg h1 h2 (fun _ _ => le_rfl)
  simp only [one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one] at s
  have h := worlds_pos (V := V)
  unfold avg
  field_simp
  simpa [mul_comm] using s

def switchAt (u : V) : (World V × Tag) ≃ (World V × Tag) where
  toFun z := (Function.update z.1 u z.2,z.1 u)
  invFun z := (Function.update z.1 u z.2,z.1 u)
  left_inv z := by simp
  right_inv z := by simp

theorem avg_isolate (u : V) (f : World V → ℝ) (g : Tag → ℝ)
    (h : ∀ x c, f (Function.update x u c) = f x) :
    avg (fun x => g (x u) * f x) = ((∑ c, g c)/700) * avg f := by
  let F := fun z : World V × Tag => g (z.1 u)*f z.1
  have z := Equiv.sum_comp (switchAt u) F
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at z
  simp only [F,switchAt,Equiv.coe_fn_mk,Function.update_self,h,← sum_mul,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at z
  have hz := worlds_pos (V := V)
  unfold avg
  field_simp
  simp only [mul_assoc,← mul_sum] at z
  norm_num at z
  linarith
def rate (t : ℕ) : ℝ := t / 700
def ltTwo (t : ℕ) (d : ℕ) : ℝ :=
  rate t ^ d + d * (1 - rate t) * rate t ^ (d-1)
def hits (t : ℕ) (A : Finset V) (x : World V) :=
  (A.filter fun v => t ≤ (x v).val).card

theorem below (t : ℕ) (ht : t ≤ 700) :
    (∑ c : Tag, ind (c.val < t))/700 = rate t := by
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

theorem above (t : ℕ) (ht : t ≤ 700) :
    (∑ c : Tag, ind (t ≤ c.val))/700 = 1-rate t := by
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

theorem single_tag (a : Tag) : (∑ c : Tag, ind (c = a))/700 = 1/700 := by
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

theorem avg_below (u : V) (t : ℕ) (ht : t ≤ 700) (f : World V → ℝ)
    (h : ∀ x c, f (Function.update x u c) = f x) :
    avg (fun x => ind ((x u).val < t) * f x) = rate t * avg f :=
  (avg_isolate u f (fun c => ind (c.val < t)) h).trans (by rw [below t ht])

theorem avg_above (u : V) (t : ℕ) (ht : t ≤ 700) (f : World V → ℝ)
    (h : ∀ x c, f (Function.update x u c) = f x) :
    avg (fun x => ind (t ≤ (x u).val) * f x) = (1-rate t) * avg f :=
  (avg_isolate u f (fun c => ind (t ≤ c.val)) h).trans (by rw [above t ht])

theorem avg_zero (t : ℕ) (ht : t ≤ 700) (A : Finset V) :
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

theorem avg_ltTwo (t : ℕ) (ht : t ≤ 700) (A : Finset V) :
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

theorem avg_own (u : V) (t : ℕ) (ht : t ≤ 700) :
    avg (fun x => ind (own G t u x)) = selfProb t (G.degree u) := by
  by_cases hu : 3 ≤ G.degree u
  · have e : ∀ x, ind (own G t u x) = 1-ind (hits t (G.neighborFinset u) x < 2) := by
      intro x
      rw [← ind_neg]; apply ind_congr; unfold own; omega
    simp_rw [e]
    rw [avg_sub,avg_const,avg_ltTwo t ht,card_neighborFinset_eq_degree]
    simp [selfProb,hu]
  · simp [own,show G.degree u ≤ 2 by omega,ind,avg_const,selfProb,hu]

theorem avg_passes (u v : V) (hv : v ∈ highN G u) (t : ℕ) (ht : t ≤ 700) :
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
def seed (t : ℕ) (x : World V) := univ.filter fun v => t ≤ (x v).val
omit [DecidableEq V] in
theorem cnt_seed (u : V) (x : World V) (t : ℕ) :
    cnt G u (seed t x) = hits t (G.neighborFinset u) x := by
  unfold cnt seed hits
  rw [G.neighborFinset_eq_filter]
  congr 1
  ext v
  simp [and_comm]
theorem rate_mem {t : ℕ} (ht : t ≤ 700) : 0 ≤ rate t ∧ rate t ≤ 1 := by
  unfold rate
  constructor
  · positivity
  · have : (t:ℝ) ≤ 700 := by exact_mod_cast ht
    linarith

theorem ltTwo_step (t n : ℕ) :
    ltTwo t (n+1) = rate t * ltTwo t n + (1-rate t)*rate t^n := by
  unfold ltTwo
  cases n with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]; ring

theorem two_mem {t : ℕ} (ht : t ≤ 700) (d : ℕ) : 0 ≤ ltTwo t d ∧ ltTwo t d ≤ 1 := by
  obtain ⟨hr,hr'⟩ := rate_mem ht
  have hs : 0 ≤ 1-rate t := by linarith
  induction d with
  | zero => simp [ltTwo]
  | succ d ih =>
    rw [ltTwo_step]
    constructor
    · exact add_nonneg (mul_nonneg hr ih.1) (mul_nonneg hs (pow_nonneg hr _))
    · have := mul_le_mul_of_nonneg_left ih.2 hr
      have := mul_le_mul_of_nonneg_left (pow_le_one₀ hr hr' (n := d)) hs
      linarith

theorem self_mem {t : ℕ} (ht : t ≤ 700) (d : ℕ) :
    0 ≤ selfProb t d ∧ selfProb t d ≤ 1 := by
  unfold selfProb
  have := two_mem ht d
  split <;> constructor <;> linarith

theorem near_mem {t : ℕ} (ht : t ≤ 700) (d : ℕ) :
    0 ≤ nearProb t d ∧ nearProb t d ≤ 1 := by
  unfold nearProb
  have h := two_mem ht (d-1)
  have h' := rate_mem ht
  have := mul_nonneg h'.1 h.1
  have := (mul_le_mul h'.2 h.2 h.1 zero_le_one).trans_eq (one_mul _)
  split <;> constructor <;> linarith
theorem self_form {t d : ℕ} (hd : 3 ≤ d) :
    selfProb t d = 1 - ((t:ℝ) + d * (700-t)) * (t:ℝ)^(d-1) / 700^d := by
  unfold selfProb ltTwo rate
  rw [ite_eq_left hd]
  obtain ⟨n,rfl⟩ : ∃ n, d = n+1 := ⟨d-1,by omega⟩
  simp only [Nat.add_sub_cancel,div_pow,pow_succ]
  field_simp

theorem near_form {t d : ℕ} (hd : 3 ≤ d) :
    nearProb t d = 1 - ((t:ℝ) + ((d-1:ℕ):ℝ) * (700-t)) * (t:ℝ)^(d-1) / 700^d := by
  unfold nearProb ltTwo rate
  rw [ite_eq_left hd]
  obtain ⟨n,rfl⟩ : ∃ n, d = n+1+1 := ⟨d-2,by omega⟩
  simp only [Nat.add_sub_cancel,div_pow,pow_succ]
  field_simp
theorem avg_seed (t : ℕ) (ht : t ≤ 700) :
    avg (fun x : World V => ((seed t x).card : ℝ)) = (Fintype.card V : ℝ)*(1-rate t) := by
  unfold seed
  simp_rw [← ind_sum]
  rw [avg_sum univ (fun u x => ind (t ≤ (x u).val))]
  have hh : ∀ u : V, avg (fun x : World V => ind (t ≤ (x u).val)) = 1-rate t := by
    intro u
    simpa only [mul_one,avg_const] using avg_above u t ht (fun _ => 1) (fun _ _ => rfl)
  simp_rw [hh]
  simp
  ring
theorem avg_scale (c : ℝ) (f : World V → ℝ) :
    avg (fun x => c*f x) = c*avg f := by
  rw [avg,avg,← mul_sum,mul_div_assoc]
theorem avg_one (t : ℕ) (ht : t ≤ 700) (A : Finset V) :
    avg (fun x => ind (hits t A x = 1)) = (A.card:ℝ)*(1-rate t)*rate t^(A.card-1) := by
  have he : ∀ x, ind (hits t A x = 1) = ind (hits t A x < 2) - ind (hits t A x = 0) := by
    intro x
    unfold ind
    split_ifs <;> first | norm_num; done | omega
  simp_rw [he]
  rw [avg_sub,avg_ltTwo t ht,avg_zero t ht,ltTwo]
  ring

theorem avg_bill (t k : ℕ) (ht : t ≤ 700) (v : V) :
    avg (fun x => Batch.bill G k (seed t x) v) = Batch.due (rate t) k (G.degree v) := by
  by_cases hv : 3 ≤ G.degree v
  · have hm : v ∉ G.neighborFinset v := by simp
    have hx : ∀ x, ind (v ∈ zeroRows G (seed t x)) =
        ind ((x v).val < t)*ind (hits t (G.neighborFinset v) x = 0) := by
      intro x
      rw [← ind_mul]
      apply ind_congr
      rw [zeroRows,mem_filter,cnt_seed]
      simp [hv,seed,and_comm]
    have hy : ∀ x, ind (v ∈ oneRows G (seed t x)) =
        ind ((x v).val < t)*ind (hits t (G.neighborFinset v) x = 1) := by
      intro x
      rw [← ind_mul]
      apply ind_congr
      rw [oneRows,mem_filter,cnt_seed]
      simp [hv,seed,and_comm]
    simp_rw [Batch.bill,hx,hy]
    rw [avg_add,avg_scale,avg_scale,
      avg_below v t ht (fun x => ind (hits t (G.neighborFinset v) x = 0))
        (by intro x c; simp only [hits_skip hm]),
      avg_below v t ht (fun x => ind (hits t (G.neighborFinset v) x = 1))
        (by intro x c; simp only [hits_skip hm]),avg_zero t ht,avg_one t ht,
      card_neighborFinset_eq_degree,Batch.due,ite_eq_left hv]
    have he : rate t^(G.degree v-1)*rate t = rate t^(G.degree v) := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    linear_combination (3*(k:ℝ)-2*(min k (G.degree v):ℕ)) * (G.degree v) * (1-rate t) * he
  · simp [Batch.bill,zeroRows,oneRows,hv,ind,avg_const,Batch.due]

#print axioms assoc_avg
#print axioms avg_ltTwo
#print axioms avg_bill
end
end WoW389.Grid
