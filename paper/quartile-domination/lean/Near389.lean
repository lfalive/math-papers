import Side389
open Finset SimpleGraph
namespace WoW389
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem total_loss (h : low G = ∅) :
    ∑ v, loss (G.degree v) ≤ 978*mult G := by
  have hz : ∀ v, loss (G.degree v) = ∑ d ∈ Icc 3 9, if G.degree v = d then loss d else 0 := by
    intro v
    by_cases hd : G.degree v ≤ 9
    · simp [mem_Icc.mpr ⟨high_only G h v,hd⟩]
    · rw [high_loss (by omega : 10 ≤ G.degree v)]
      symm
      refine sum_eq_zero fun d hd' => ?_
      rw [ite_eq_right (by have := (mem_Icc.mp hd').2; omega : G.degree v ≠ d)]
  simp_rw [hz]
  rw [sum_comm]
  calc
    _ ≤ ∑ d ∈ Icc 3 9, loss d * mult G := by
      refine sum_le_sum fun d _ => ?_
      rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ (freq_le G d)
    _ = 978*mult G := by
      rw [← sum_mul]
      have hh : (∑ d ∈ Icc 3 9, loss d) = 978 := by decide +kernel
      rw [hh]

theorem losses {A : Finset V} (h : ∀ v ∈ A, 2 ≤ cnt G v Aᶜ) :
    (∑ x ∈ A, loss (cnt G x Aᶜ)) + 234*cut G A ≤
    (∑ x ∈ A, loss (G.degree x)) + 234*(∑ x ∈ A, G.degree x) := by
  unfold cut edges
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  have ht := cnt_sum G v A
  have := loss_diff _ _ (h v hv) (show cnt G v Aᶜ ≤ G.degree v by omega)
  omega

theorem near_obstruction (hn : 2 < Fintype.card V) (hq : quart G = 4)
    (hm : 3 ≤ mult G) (hf : fails G) (B : Finset V) :
    11 * mult G + 26 * cut G B ≤ 13 * ∑ v, G.degree v := by
  obtain ⟨hz,hcard,hg,_⟩ := tight4 G hn hq hm hf
  obtain ⟨A,ha⟩ := max_exists G
  have hc : Fintype.card V = 2 * gamma G := by omega
  have atA : ∀ v ∈ A, 2 ≤ cnt G v Aᶜ := by
    intro v hv
    have := across G (max_compl G ha) (show v ∉ Aᶜ by simpa using hv)
    have := high_only G hz v
    omega
  have atB : ∀ v ∈ Aᶜ, 2 ≤ cnt G v A := by
    intro v hv
    have := across G ha (mem_compl.mp hv)
    have := high_only G hz v
    omega
  have atA' : ∀ v ∈ Aᶜᶜ, 2 ≤ cnt G v Aᶜ := by simpa only [compl_compl] using atA
  have atB' : ∀ v ∈ Aᶜ, 2 ≤ cnt G v Aᶜᶜ := by simpa only [compl_compl] using atB
  have h₁ := side atB atA (balanced G hz hc ha).le
  have h₂ := side atA' atB' (balanced G hz hc (max_compl G ha)).le
  have h₃ := losses G atA
  have h₄ := losses G atB'
  rw [compl_compl] at h₂
  rw [cut_compl,compl_compl] at h₄
  have := total_loss G hz
  have := sum_add_sum_compl A (fun v => loss (G.degree v))
  have := sum_add_sum_compl A (fun v => G.degree v)
  have := card_compl_add_card A
  have := ha B
  omega

theorem near (hn : 2 < Fintype.card V) (hq : quart G = 4)
    (hm : 3 ≤ mult G) {A : Finset V}
    (hcut : 13 * (∑ v, G.degree v) < 11 * mult G + 26 * cut G A) :
    gamma G + 1 ≤ mult G * (quart G + (low G).card) :=
  Nat.lt_of_not_ge (fun hf => (not_le.mpr hcut) (near_obstruction G hn hq hm hf A))
end
end WoW389
#print axioms WoW389.near
