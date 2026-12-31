import ChFourteen

open Finset
namespace ChainCount

def unitSign (x : ℤ) := if x%3=1 then x else -x

theorem unit_mod {x : ℤ} (hx : x%3≠0) : unitSign x % 3 = 1 := by
  unfold unitSign
  split <;> omega

theorem unit_inj {L : ℕ} {v : Fin L → ℤ} (hi : Function.Injective v)
    (hp : ∀ x, 0<v x) : Function.Injective (fun x => unitSign (v x)) := by
  intro x y h
  have := hp x
  have := hp y
  apply hi
  change unitSign (v x) = unitSign (v y) at h
  unfold unitSign at h
  split at h <;> split at h <;> omega

variable {α : Type} [DecidableEq α] [Fintype α] {L : ℕ}

theorem sym_step {s : Finset α} {i : α} (hi : i ∉ s)
    {u : α → Fin L → ℤ}
    (y : ℤ) : L * sym (insert i s) u y  =
      (∑ x, sym s u (y - -u i x)) + ∑ x, sym s u (y-u i x) := by
  have hm (B : Finset α) (hb : B ∈ s.powerset) : i ∉ B := fun he => hi (mem_powerset.mp hb he)
  have hcount (B : Finset α) (w : ℤ) :
      count s (signed u (insert i B)) w = count s (signed u B) w := by
    have h (z : α → Fin L) :
        ∑ j ∈ s, signed u (insert i B) j (z j) = ∑ j ∈ s, signed u B j (z j) := by
      refine sum_congr rfl fun j hj => ?_
      simp [signed, show j≠i by rintro rfl; exact hi hj]
    simp only [count,h]
  unfold sym
  rw [sum_powerset_insert hi,mul_add,mul_sum,mul_sum,
      sum_comm (s := (univ : Finset (Fin L))),sum_comm (s := (univ : Finset (Fin L)))]
  refine congrArg₂ (· + ·) (sum_congr rfl fun B hb => ?_) (sum_congr rfl fun B _ => ?_)
  · rw [count_insert hi]
    refine sum_congr rfl fun x _ => ?_
    rw [show signed u B i x = -u i x from ite_eq_right (hm _ hb)]
  · rw [count_insert hi]
    refine sum_congr rfl fun x _ => ?_
    rw [hcount, show signed u (insert i B) i x = u i x from ite_eq_left (mem_insert_self _ _)]

theorem unit_sym (u : α → Fin L → ℤ) (s : Finset α) (y : ℤ) :
    sym s u y = sym s (fun i x => unitSign (u i x)) y := by
  by_cases hL : 0<L
  · induction s using Finset.induction_on generalizing y with
    | empty => simp only [sym,powerset_empty,sum_singleton,count_nil]
    | @insert i s hi ih =>
      apply mul_left_cancel₀ (show (L:ℤ)≠0 by omega)
      rw [sym_step hi,sym_step hi,←sum_add_distrib,←sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [ih,ih (y-u i x)]
      by_cases h : u i x%3=1
      · simp only [unitSign,ite_eq_left h]
      · simp only [unitSign,ite_eq_right h,neg_neg]
        exact add_comm _ _
  · have e : L=0 := by omega
    subst L
    have h : u=(fun i x => unitSign (u i x)) := by funext i x; exact Fin.elim0 x
    exact congrArg (fun f => sym s f y) h

end ChainCount

#print axioms ChainCount.unit_mod
#print axioms ChainCount.unit_inj
#print axioms ChainCount.sym_step
#print axioms ChainCount.unit_sym
