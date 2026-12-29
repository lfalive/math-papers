import PrivateExtract
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Lattice.Fold

namespace RecurrentBasis.Cube

open Finset
open scoped Classical

lemma budget (n : ℕ) :
    (n+1)*(n+2) ≤ 2^(2*(Nat.log 2 n+3)) := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
  have h' : n+2 ≤ 2^(Nat.log 2 n+3) := by
    rw [show Nat.log 2 n+3 = (Nat.log 2 n).succ+2 by omega,pow_add]
    omega
  rw [Nat.mul_comm 2,pow_mul,pow_two]
  exact Nat.mul_le_mul (by omega) h'

structure Plan where
  need : ℕ → Prop
  pool : ℕ → Finset ℕ
  trial : ℕ → ℕ → Trial
  width : ℕ → ℕ
  localBound : ∀ n, need n → Local (pool n) (trial n) (width n)
  plenty : ∀ n, need n →
    (width n)^2*2^(width n)*(2*(Nat.log 2 n+3)) ≤ (pool n).card

namespace Plan

variable (p : Plan)

def win (n : ℕ) (b : ℕ → Bool) : Prop :=
  p.need n → ∃ i ∈ p.pool n, hit (p.trial n i) b

noncomputable def good (U : Finset ℕ) (m : ℕ) :=
  U.powerset.filter fun B => ∀ n < m, p.win n (code B)

noncomputable def fail (U : Finset ℕ) (n : ℕ) :=
  U.powerset.filter fun B => ¬p.win n (code B)

lemma cost {U : Finset ℕ} {n : ℕ} (hu : ∀ i ∈ p.pool n, (p.trial n i).support ⊆ U) :
    (n+1)*(n+2)*(p.fail U n).card ≤ U.powerset.card := by
  by_cases hn : p.need n
  · apply le_trans _ (bound (p.localBound n hn) hu (p.plenty n hn))
    apply Nat.mul_le_mul (budget n)
    apply card_le_card
    intro B hB
    obtain ⟨hb,hm⟩ := mem_filter.mp hB
    exact mem_filter.mpr ⟨hb,fun i hi h => hm (fun _ => ⟨i,hi,h⟩)⟩
  have e : p.fail U n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro B hB
    exact (mem_filter.mp hB).2 (fun h => (hn h).elim)
  simp [e]

lemma retain {U : Finset ℕ} {m : ℕ}
    (hu : ∀ n < m, ∀ i ∈ p.pool n, (p.trial n i).support ⊆ U) :
    U.powerset.card ≤ (m+1)*(p.good U m).card := by
  induction m with
  | zero =>
    have e : p.good U 0 = U.powerset := by
      apply filter_true_of_mem
      intro B _ n hn
      omega
    simp [e]
  | succ m ih =>
    have hold := ih (fun n hn => hu n (by omega))
    have hcost := p.cost (hu m (by omega))
    have sub : p.good U m ⊆ p.good U (m+1) ∪ p.fail U m := by
      intro B hB
      obtain ⟨hb,hw⟩ := mem_filter.mp hB
      by_cases hh : p.win m (code B)
      · apply mem_union.mpr
        left
        refine mem_filter.mpr ⟨hb,fun n hn => ?_⟩
        by_cases e : n = m
        · rwa [e]
        exact hw n (by omega)
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨hb,hh⟩))
    have hcard := (card_le_card sub).trans (card_union_le _ _)
    have hboth := Nat.mul_le_mul_left (m+1) hcard
    have hs := Nat.mul_le_mul_left (m+2) (hold.trans hboth)
    rw [← mul_assoc,mul_comm (m+2) (m+1),mul_add] at hs
    apply Nat.le_of_mul_le_mul_left (c := m+1) _ (by omega)
    rw [← mul_assoc]
    change (m+1)*_ ≤ (m+1)*(m+2)*(p.good U (m+1)).card
    rw [show (m+2)*U.powerset.card = (m+1)*U.powerset.card + U.powerset.card by ring] at hs
    omega

lemma anyPrefix (m : ℕ) : ∃ b, ∀ n < m, p.win n b := by
  let U := (range m).biUnion fun n => (p.pool n).biUnion fun i => (p.trial n i).support
  have hu (n : ℕ) (hn : n < m) (i : ℕ) (hi : i ∈ p.pool n) :
      (p.trial n i).support ⊆ U :=
    fun _ h => mem_biUnion.mpr ⟨n,mem_range.mpr hn,mem_biUnion.mpr ⟨i,hi,h⟩⟩
  have hs := p.retain hu
  have hp := card_pos.mpr (powerset_nonempty U)
  have hg : 0 < (p.good U m).card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hs
    omega
  obtain ⟨B,hB⟩ := card_pos.mp hg
  exact ⟨code B,(mem_filter.mp hB).2⟩

lemma closed (n : ℕ) : IsClosed {b | p.win n b} := by
  by_cases hn : p.need n
  · have e : {b | p.win n b} =
        ⋃ i ∈ p.pool n, ⋂ z ∈ (p.trial n i).support,
          {b : ℕ → Bool | b z = (p.trial n i).target z} := by
      ext b
      simp [win,hn,hit]
    rw [e]
    refine isClosed_biUnion_finset fun i _ => isClosed_iInter fun z =>
      isClosed_iInter fun _ => ?_
    exact (isClosed_discrete {(p.trial n i).target z}).preimage
      (continuous_apply (A := fun _ : ℕ => Bool) z)
  simp [win,hn]

theorem select : ∃ b, ∀ n, p.win n b := by
  let C (n : ℕ) := {b | p.win n b}
  have hfin (s : Finset ℕ) : (Set.univ ∩ ⋂ n ∈ s, C n).Nonempty := by
    obtain ⟨b,hb⟩ := p.anyPrefix (s.sup id + 1)
    refine ⟨b,Set.mem_univ _,Set.mem_iInter.mpr fun n => Set.mem_iInter.mpr fun hn => ?_⟩
    exact hb n (Nat.lt_succ_of_le (le_sup (f := id) hn))
  obtain ⟨b,_,h⟩ := isCompact_univ.inter_iInter_nonempty C p.closed hfin
  exact ⟨b,Set.mem_iInter.mp h⟩

end Plan

end RecurrentBasis.Cube
