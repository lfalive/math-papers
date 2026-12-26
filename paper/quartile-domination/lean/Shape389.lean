import Prune389

/-! Local laws closed under removing a coordinate and conditioning on it. -/
open Finset SimpleGraph
namespace WoW389.Lottery
noncomputable section
open Pri.Arith

def times (p : ℝ) (f : ℕ → ℝ) : ℕ → ℝ := fun k => (1-p)*f k + p*f (k+1)

def iterate (p : ℝ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
| 0, f => f
| n+1, f => iterate p n (times p f)

def starMean (d j : ℕ) := bin p (d-j) (iterate (p*rho) j diff)
def gain (d j : ℕ) := p * (starMean d j - bin p d diff)

theorem gain_zero (d : ℕ) : gain d 0 = 0 := by simp [gain,starMean,iterate]

variable {V : Type} [DecidableEq V]

def spike (A : Finset V) (z : V) : ℕ := if z ∈ A then 1 else 0
def addAt (b : V → ℕ) (A : Finset V) (z : V) := b z + spike A z

def law (H : Net V) (A : Finset V) (b : V → ℕ) (m : ℝ) (L : Lin V) :=
  ∀ U ⊆ A, mom L U = m * p^U.card * rho^(count H U + ∑ x ∈ U, b x)

theorem spike_sum (A U : Finset V) : ∑ z ∈ U, spike A z = (A ∩ U).card := by
  unfold spike
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h : U.filter (fun x => x ∈ A) = A ∩ U := by ext; simp [and_comm]
  simp [h]

theorem coupled.law {L : Lin V} {H : Net V} (hl : coupled L H) (A : Finset V) :
    Lottery.law H A (fun _ => 0) 1 L := by
  intro U _
  simp [hl.2]

theorem law.sub {L : Lin V} {H : Net V} {m : ℝ} {A B : Finset V} {b : V → ℕ}
    (hl : law H A b m L) (hs : B ⊆ A) : law H B b m L :=
  fun U hU => hl U (hU.trans hs)

theorem law.conditional {L : Lin V} {H : Net V} {m : ℝ} {A : Finset V} {b : V → ℕ}
    (hl : law H A b m L) (hs : simple H) {u : V} (hu : u ∈ A) :
    law H (A.erase u) (addAt b (nbr H u)) (m*(p*rho^(b u))) (given L u) := by
  intro U hU
  have hn : u ∉ U := fun h => notMem_erase _ _ (hU h)
  have ht : insert u U ⊆ A := insert_subset hu (hU.trans (erase_subset _ _))
  rw [mom_given,hl _ ht,count_insert hs hn,sum_insert hn,card_insert_of_notMem hn,pow_succ p]
  unfold addAt
  rw [sum_add_distrib,spike_sum]
  simp only [pow_add]
  ring

theorem law.total {L : Lin V} {H : Net V} {m : ℝ} {A : Finset V} {b : V → ℕ}
    (hl : law H A b m L) : mass L = m := by
  have e := hl ∅ (empty_subset _)
  simpa [zero_mom,count,arcs] using e

theorem coupled.center {L : Lin V} {H : Net V} (hl : coupled L H) (hs : simple H)
    {v : V} {A : Finset V} (hv : v ∉ A) :
    Lottery.law H A (spike (nbr H v)) p (given L v) := by
  intro U hU
  have hn : v ∉ U := fun h => hv (hU h)
  rw [mom_given,hl.2,count_insert hs hn,card_insert_of_notMem hn,spike_sum,pow_succ']

theorem average_star {L : Lin V} {A D : Finset V} (hD : D ⊆ A) (m : ℝ)
    (hm : ∀ U ⊆ A, mom L U = m * p^U.card * rho^(D ∩ U).card) (f : ℕ → ℝ) :
    L (fun X => f (hits A X)) = m * bin p (A.card-D.card) (iterate (p*rho) D.card f) := by
  induction D using Finset.induction_on generalizing A f with
  | empty =>
    have he : ∀ U ⊆ A, mom L U = m * p^U.card := fun U hU => by simpa using hm U hU
    have hh : L (fun X => f (hits A X)) = m * bin p A.card f := by
      clear hm hD
      induction A using Finset.induction_on generalizing f with
      | empty =>
        have e := he ∅ (by simp)
        simp [zero_mom] at e
        simp only [hits,empty_inter,card_empty,const,e,bin_zero,mul_comm]
      | @insert u A hu ih =>
        have hi := fun f => ih f (fun U hU => he U (hU.trans (subset_insert u _)))
        have ht : ∀ U ⊆ A, mom L (insert u U) = p*mom L U := by
          intro U hU
          rw [he _ (insert_subset_insert u hU),he _ (hU.trans (subset_insert _ _)),
            card_insert_of_notMem (fun h => hu (hU h)),pow_succ]
          ring
        rw [hits_expand _ hu,given_apply,indep_on ht _ (by
          intro X; simp only [hits_stable (Subset.refl A)]),sub,hi,hi,card_insert_of_notMem hu,bin_succ]
        ring
    simpa [iterate] using hh
  | @insert u D hu ih =>
    obtain ⟨huA,hDA⟩ := insert_subset_iff.mp hD
    have he : D ⊆ A.erase u := fun z hz => mem_erase.mpr
      ⟨fun e => hu (e ▸ hz),hDA hz⟩
    have ht : ∀ U ⊆ A.erase u, mom L U = m * p^U.card * rho^(D ∩ U).card := by
      intro U hU
      have hn : u ∉ U := fun h => notMem_erase _ _ (hU h)
      rw [hm _ (hU.trans (erase_subset _ _)),show insert u D ∩ U = D ∩ U by ext; simp; grind]
    have hi : ∀ U ⊆ A.erase u, mom L (insert u U) = (p*rho)*mom L U := by
      intro U hU
      have hn : u ∉ U := fun h => notMem_erase _ _ (hU h)
      have h1 : insert u U ⊆ A := insert_subset huA (hU.trans (erase_subset _ _))
      rw [hm _ h1,ht _ hU,show insert u D ∩ insert u U = insert u (D ∩ U) by ext; simp; tauto,
        card_insert_of_notMem hn,card_insert_of_notMem (by simp [hn]),pow_succ,pow_succ]
      ring
    have eq : L (fun X => f (hits A X)) = L (fun X => times (p*rho) f (hits (A.erase u) X)) := by
      conv_lhs => rw [← insert_erase huA]
      rw [hits_expand _ (notMem_erase _ _),given_apply,indep_on hi _ (by
        intro X; simp only [hits_stable (Subset.refl (A.erase u))]),sub]
      unfold times shift
      rw [add,scale,scale]
      ring
    rw [eq,ih he ht,card_erase_of_mem huA,card_insert_of_notMem hu,iterate,
      show A.card - 1 - D.card = A.card - (D.card+1) by omega]

#print axioms average_star
end
end WoW389.Lottery
