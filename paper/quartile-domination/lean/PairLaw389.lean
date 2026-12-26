import Net389

/-! Finite coupled Bernoulli sampling on auxiliary graphs of degree at most two. -/
open Finset
namespace WoW389.Lottery
noncomputable section

def Q : ℝ := 527/1000
def p : ℝ := 277729/1000000
def r : ℝ := 1-p
def rho : ℝ := (2*Q-1)/p
theorem p_eq : p = Q^2 := by norm_num [p,Q]
theorem q_ok : 0 ≤ Q ∧ Q ≤ 1 := by norm_num [Q]
theorem p_ok : 0 < p ∧ p < 1 := by norm_num [p]
theorem r_ok : 0 < r := sub_pos.mpr p_ok.2
theorem rho_ok : 0 ≤ rho ∧ rho ≤ 1 := by norm_num [rho,p,Q]
theorem pair_rate : Q^2*rho = 2*Q-1 := by norm_num [rho,p,Q]

variable {V : Type} [DecidableEq V]

def coupled (L : Lin V) (H : Net V) :=
  Pos L ∧ ∀ U, mom L U = p^U.card * rho^(count H U)

def gate (L : Lin V) (x y : V) : Lin V :=
  (2*Q-1) • L + (1-Q) • cut L x + (1-Q) • cut L y

theorem gate_pos {L : Lin V} (h : Pos L) (x y : V) : Pos (gate L x y) :=
  fun _ hf => add_nonneg (add_nonneg
    (mul_nonneg (show 0 ≤ 2*Q-1 by norm_num [Q]) (h _ hf))
    (mul_nonneg (sub_nonneg.mpr q_ok.2) (h _ fun X => hf (X.erase x))))
    (mul_nonneg (sub_nonneg.mpr q_ok.2) (h _ fun X => hf (X.erase y)))

def passes (U : Finset V) (x : V) := if x ∈ U then Q else 1

theorem gate_mom (L : Lin V) (x y : V) (U : Finset V) :
    mom (gate L x y) U = mom L U * (passes U x * passes U y) *
      rho^(if x ∈ U ∧ y ∈ U then 1 else 0 : ℕ) := by
  change (2*Q-1) * mom L U + (1-Q)*mom (cut L x) U + (1-Q)*mom (cut L y) U = _
  rw [mom_cut,mom_cut]
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;>
    simp only [hx,hy,passes,↓reduceIte,true_and,false_and,pow_one,pow_zero] <;>
    norm_num [rho,p,Q] <;> ring

theorem ports_prod (U : Finset V) {x y : V} (hne : x ≠ y) :
    ∏ v ∈ U, Q^(if x=v ∨ y=v then 1 else 0 : ℕ) = passes U x * passes U y := by
  have h : ∀ v : V, Q^(if x=v ∨ y=v then 1 else 0 : ℕ) =
      (if v=x then Q else 1)*(if v=y then Q else 1) := by
    intro v
    by_cases he : v=x
    · subst v; simp [hne]
    · by_cases he' : v=y
      · subst v; simp [hne.symm]
      · simp [he,he',Ne.symm he,Ne.symm he']
  simp_rw [h]
  rw [prod_mul_distrib,prod_ite_eq',prod_ite_eq']
  rfl

theorem coupled_aux [Fintype V] (H : Net V) (hs : simple H) (t : V → ℕ) :
    ∃ L : Lin V, Pos L ∧ ∀ U, mom L U =
      (∏ v ∈ U, Q^(t v + degree H v)) * rho^(count H U) := by
  induction H using Finset.induction_on with
  | empty =>
    obtain ⟨L,hl,hm⟩ := independent (fun v => Q^(t v))
      (fun _ => ⟨pow_nonneg q_ok.1 _,pow_le_one₀ q_ok.1 q_ok.2⟩)
    exact ⟨L,hl,fun U => by simp [hm,degree,ports,count,arcs]⟩
  | @insert e H he ih =>
    obtain ⟨x,y⟩ := e
    have hn := hs.ne (mem_insert_self _ _)
    obtain ⟨L,hl,hm⟩ := ih (hs.sub (subset_insert _ _))
    refine ⟨gate L x y,gate_pos hl _ _,?_⟩
    intro U
    rw [gate_mom,hm,count_more he,pow_add,← ports_prod U hn]
    have eq : ∀ v, Q^(t v + degree (insert (x,y) H) v) =
        Q^(t v + degree H v) * Q^(if x=v ∨ y=v then 1 else 0 : ℕ) := by
      intro v
      rw [degree_more he,← add_assoc,pow_add]
    simp_rw [eq]
    rw [prod_mul_distrib]
    ring

theorem coupled_exists [Fintype V] {H : Net V} (hc : chain H) : ∃ L : Lin V, coupled L H := by
  obtain ⟨L,hl,hm⟩ := coupled_aux H hc.1 (fun v => 2-degree H v)
  refine ⟨L,hl,fun U => ?_⟩
  simp_rw [hm,fun v => Nat.sub_add_cancel (hc.2 v),← p_eq,prod_const]

theorem coupled.mass_one {L : Lin V} {H : Net V} (hc : coupled L H) : mass L = 1 := by
  rw [← zero_mom,hc.2]
  simp [count,arcs]

theorem coupled.single {L : Lin V} {H : Net V} (hc : coupled L H) (hs : simple H)
    (v : V) : mom L {v} = p := by
  rw [hc.2]
  have he : count H {v} = 0 := by
    rw [← insert_empty_eq v,count_insert hs (notMem_empty _)]
    simp [count,arcs]
  simp [he]

#print axioms coupled_exists
end
end WoW389.Lottery
