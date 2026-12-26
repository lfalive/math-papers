import Column389
open Finset SimpleGraph
namespace WoW389
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G} {A : Finset V}

theorem profit_bound (h : ∀ v ∈ Aᶜ, 2 ≤ cnt G v A) (hg : A.card ≤ gamma G) :
    ∑ x ∈ A, profit G A x * spread G A x ≤ 120*((big G A).card:ℝ) := by
  have hp : ∀ v ∈ smallCol G A, 2 ≤ (mat G A v).card :=
    fun v hv => h v (mem_sdiff.mp hv).1
  obtain ⟨J,hj,hj',hbound⟩ := keep_many A (smallCol G A) (mat G A)
    (fun _ _ => filter_subset _ _) hp (profit G A)
  let K := J.filter (fun x => 1 ≤ cnt G x (big G A))
  have hK : K ⊆ J := filter_subset _ _
  have hh : ∀ v ∈ Aᶜ \ big G A, 2 ≤ cnt G v (A \ K) := by
    intro v hv
    apply (hj' v hv).trans
    apply card_le_card
    intro u hu
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hu
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,fun e => hn (hK e)⟩,he⟩
  have hle : edges G K (big G A) ≤ K.card + 2*(big G A).card := by
    by_contra! e
    exact (not_lt.mpr hg) (exchange G (P := big G A) (hK.trans hj)
      (fun v hv => (mem_filter.mp hv).2) hh e)
  apply hbound.trans
  have he : ∑ x ∈ K, profit G A x = ∑ x ∈ J, profit G A x :=
    sum_subset hK (fun x hx he => by
      have ht : cnt G x (big G A) = 0 := by
        by_contra hn
        exact he (mem_filter.mpr ⟨hx,by omega⟩)
      simp [profit,ht])
  rw [← he]
  have hsum : (∑ x ∈ K, profit G A x) + 60*(K.card:ℝ) = 60*(edges G K (big G A):ℝ) := by
    unfold edges
    rw [Nat.cast_sum,mul_sum]
    conv_lhs => rhs; rw [show 60*(K.card:ℝ) = ∑ _x ∈ K, (60:ℝ) by simp [mul_comm]]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [profit,Nat.cast_sub (mem_filter.mp hx).2]
    push_cast
    ring
  have he' : (edges G K (big G A):ℝ) ≤ (K.card:ℝ) + 2*((big G A).card:ℝ) := by
    exact_mod_cast hle
  linarith

theorem side (h : ∀ v ∈ Aᶜ, 2 ≤ cnt G v A) (h' : ∀ v ∈ A, 2 ≤ cnt G v Aᶜ)
    (hg : A.card ≤ gamma G) :
    147*A.card + (∑ x ∈ A, tax (cnt G x Aᶜ)) ≤
      (∑ x ∈ A, loss (cnt G x Aᶜ)) + (∑ v ∈ Aᶜ, tax (cnt G v A)) := by
  have hh := profit_bound h hg
  have he : ∀ x ∈ A, (147:ℝ) + tax (cnt G x Aᶜ) ≤
      (loss (cnt G x Aᶜ):ℝ) + 267*cnt G x (cols G A 2) + 117*cnt G x (cols G A 3) +
       81*cnt G x (cols G A 4) + profit G A x * spread G A x := by
    intro x hx
    have hp := price _ (cnt G x (cols G A 2)) (cnt G x (cols G A 3)) (cnt G x (cols G A 4))
      (h' x hx)
    have hd := decomp_cnt h x
    have hz : cnt G x Aᶜ - cnt G x (cols G A 2) - cnt G x (cols G A 3) -
        cnt G x (cols G A 4) - 1 = cnt G x (big G A) - 1 := by omega
    rw [hz] at hp
    rw [spread_eq h hx,profit]
    exact hp
  have hs := sum_le_sum he
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hs
  have ht := tax_eq h
  unfold budgetCol edges at ht
  simp only [Nat.cast_sum] at ht
  have goal : (147:ℝ)*A.card + (∑ x ∈ A, (tax (cnt G x Aᶜ):ℝ)) ≤
      (∑ x ∈ A, (loss (cnt G x Aᶜ):ℝ)) + (∑ v ∈ Aᶜ, (tax (cnt G v A):ℝ)) := by
    linarith only [hs,ht,hh]
  exact_mod_cast goal
end
end WoW389
#print axioms WoW389.side
