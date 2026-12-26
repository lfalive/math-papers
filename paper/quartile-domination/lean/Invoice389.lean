import Scrub389

/-! Charge the forced rows to their unique deleted neighbour and apply
the original transversal bound with k = 23. -/
open Finset SimpleGraph
namespace WoW389.Grid
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
theorem image_sum (D : Finset V) (a : V → V) (f : V → ℕ) :
    ∑ v ∈ D.image a, f v ≤ ∑ u ∈ D, f (a u) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert u D hu ih =>
    rw [image_insert,sum_insert hu]
    by_cases he : a u ∈ D.image a
    · rw [insert_eq_of_mem he]
      exact ih.trans (Nat.le_add_left _ _)
    · rw [sum_insert he]
      exact Nat.add_le_add_left ih _

def net (a : V → V) (x : World V) :=
  ∑ u ∈ remove G a x, income G ((x u).val+1) u (a u) x

theorem cover_debit (a : V → V) (x : World V) :
    69 * net G a x +
      2 * ((∑ v ∈ forced G a x, (min 23 (G.degree v) - 1):ℕ):ℝ) ≤
        69 * (remove G a x).card := by
  have h1 : (∑ v ∈ forced G a x, (min 23 (G.degree v) - 1)) ≤
      ∑ u ∈ debit G a x, min 23 (G.degree (a u)) :=
    (sum_le_sum (s := forced G a x) fun v _ => Nat.sub_le (min 23 (G.degree v)) 1).trans
      ((sum_le_sum_of_subset (show forced G a x ⊆ (debit G a x).image a from inter_subset_right)).trans
        (image_sum (debit G a x) a (fun v => min 23 (G.degree v))))
  have h1' : ((∑ v ∈ forced G a x, (min 23 (G.degree v) - 1):ℕ):ℝ) ≤
      ((∑ u ∈ debit G a x, min 23 (G.degree (a u)):ℕ):ℝ) := by exact_mod_cast h1
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1' (by norm_num))) ?_
  unfold debit net
  rw [Nat.cast_sum,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  have hr : (69:ℝ) * (remove G a x).card = ∑ _u ∈ remove G a x, (69:ℝ) := by
    rw [sum_const,nsmul_eq_mul,mul_comm]
  rw [hr]
  refine sum_le_sum fun u hu => ?_
  have he := (mem_filter.mp hu).2.2.2
  rw [income,ite_eq_left he]
  by_cases hp : passes G ((x u).val+1) u (a u) x <;> simp [hp,credit]; linarith

theorem invoice (a b : V → V) (x : World V) :
    69*(gamma G:ℝ) + 69*net G a x + 2*(free G b x).card ≤
      67*((seed 574 x).card:ℝ) + 2*(Fintype.card V:ℝ) +
      69*(low G).card + ∑ v, Batch.bill G 23 (seed 574 x) v := by
  let S := seed 574 x
  let R := S \ remove G a x
  have h := (trimmed G a x).patch (k := 23) (by decide)
  have he : 69*(gamma G:ℝ) + 2*(((zeroRows G S).card:ℝ) +
      ((∑ v ∈ oneRows G S, min 23 (G.degree v):ℕ):ℝ)) ≤
      69*((R.card:ℝ) + (low G \ R).card + (zeroRows G S).card + (oneRows G S).card) +
      2*(pool G S).card +
      2*((∑ v ∈ forced G a x, (min 23 (G.degree v)-1):ℕ):ℝ) := by
    exact_mod_cast h
  have h1 : ((pool G S).card:ℝ)+(free G b x).card+S.card ≤ Fintype.card V :=
    by exact_mod_cast free_count G b x
  have h2 : (R.card:ℝ) + (remove G a x).card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (initial G a x)
  have h3 : ((low G \ R).card:ℝ) ≤ (low G).card := by
    exact_mod_cast (card_le_card (show low G \ R ⊆ low G from sdiff_subset))
  rw [Batch.bill_total]
  dsimp only [S] at *
  norm_num only [Nat.cast_ofNat,Nat.reduceMul]
  linarith only [he,h1,h2,h3,cover_debit G a x]

def unitIncome (t : ℕ) (u a : V) (x : World V) :=
  ind ((x u).val = t) * income G (t+1) u a x

def designated (a : ℕ → V → V) (x : World V) (u : V) := a ((x u).val+1) u

theorem split_net (a : ℕ → V → V) (x : World V) :
    net G (designated a x) x = ∑ t ∈ Ico 574 630, ∑ u, unitIncome G t u (a (t+1) u) x := by
  rw [net,remove,sum_filter,sum_comm (s := Ico 574 630)]
  refine sum_congr rfl fun u _ => ?_
  simp only [unitIncome,ind,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_Ico,designated]
  by_cases he : eligible G ((x u).val+1) u (a ((x u).val+1) u) x
  · simp [he,seed]
  · simp [he,income]

theorem avg_unit (t : ℕ) (ht : t < 700) (u a : V) (ha : a ∈ highN G u) :
    avg (unitIncome G t u a) = avg (income G (t+1) u a)/700 := by
  have h : ∀ c : Tag, c.val = t ↔ c = ⟨t,ht⟩ := fun _ => ⟨fun e => Fin.ext e,fun e => congrArg Fin.val e⟩
  unfold unitIncome
  rw [avg_isolate u (income G (t+1) u a)
    (fun c => ind (c.val = t)) (stable G (t+1) u a ha)]
  simp_rw [h]
  rw [single_tag]
  ring

theorem avg_net (a : ℕ → V → V) (ha : ∀ t ∈ Icc 574 630, ∀ u, a t u ∈ highN G u) :
    avg (fun x => net G (designated a x) x) =
    (∑ t ∈ Ico 574 630, ∑ u, avg (income G (t+1) u (a (t+1) u)))/700 := by
  rw [funext (split_net G a),avg_sum (Ico 574 630)
      (fun t x => ∑ u, unitIncome G t u (a (t+1) u) x),div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun t ht => ?_
  rw [avg_sum univ (fun u x => unitIncome G t u (a (t+1) u) x),sum_mul]
  refine sum_congr rfl fun u _ => ?_
  obtain ⟨hl,hu⟩ := mem_Ico.mp ht
  exact (avg_unit G t (by omega) u _ (ha _ (mem_Icc.mpr ⟨by omega,by omega⟩) u)).trans
    (div_eq_mul_inv _ _)

theorem avg_free (a : V → V) (ha : ∀ u, a u ∈ highN G u) :
    rate 574 * (∑ u, avg (income G 574 u (a u))) ≤
      avg (fun x => ((free G a x).card:ℝ)) := by
  unfold free
  simp_rw [← ind_sum,ind_mul]
  rw [avg_sum univ (fun u x => ind (u ∉ seed 574 x) * ind (eligible G 574 u (a u) x)),mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [← avg_below u 574 (by decide) _ (stable G 574 u (a u) (ha u))]
  apply avg_mono
  intro x
  rw [show ind (u ∉ seed 574 x) = ind ((x u).val < 574) from ind_congr (by simp [seed])]
  exact mul_le_mul_of_nonneg_left (income_le G _ _ _ x) (ind_nn _)

#print axioms invoice
#print axioms avg_net
#print axioms avg_free
end
end WoW389.Grid
