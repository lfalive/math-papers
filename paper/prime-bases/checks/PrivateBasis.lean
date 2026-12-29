import PrivateTrials
import Mathlib.Data.Nat.Prime.Defs

namespace RecurrentBasis

def Joint (B : Set ℕ) : Prop :=
  ∃ q : ℕ → ℕ, ∀ u : ℕ, ∃ K : ℕ, ∀ k ≥ K,
    q k ∈ B ∧ 2^k ≤ q k ∧ 2*q k ≤ 3*2^k ∧
    ∀ p ∈ B, 0 < p → p ≤ u →
      p < q k ∧ 2^k < p+q k ∧ p+q k < 2^(k+1) ∧ Only B p (p+q k)

theorem thin {A : Set ℕ} (ha : Rich A) (P : ℕ) :
    ∃ B ⊆ A, (∀ x ∈ A, x ≤ P → x ∈ B) ∧
      (∀ n, Even n → (Sum A n ↔ Sum B n)) ∧
      (∃ M : ℕ, ∀ n ≥ M, Even n → Sum B n) ∧ Joint B := by
  obtain ⟨M,h,q,hP,hs⟩ := setup ha P
  obtain ⟨b,hb⟩ := hs.plan.select
  refine ⟨chosen A M h q b,inheritChoice,?_,?_,⟨M,fun _ => hs.represent hb⟩,q,?_⟩
  · exact fun x hx hle => hs.guarantee hx (.inl (hle.trans hP))
  · intro n he
    constructor
    · intro ht
      rcases le_total n M with hn|hn
      · exact hs.prefixSum hn ht
      exact hs.represent hb hn he
    rintro ⟨x,hx,y,hy,heq⟩
    exact ⟨x,inheritChoice hx,y,inheritChoice hy,heq⟩
  intro u
  obtain ⟨J,hJ⟩ := hs.tend u
  refine ⟨J+M+10,fun k hk => ?_⟩
  have hk' : M+10 ≤ k := by omega
  have hi := hs.key k hk'
  exact ⟨hs.keyChosen hk',hi.lo,hi.hi,fun p hp hp' hpu =>
    hs.individual hk' hp' (hpu.trans (hJ k (by omega))) hp⟩

def primes : Set ℕ := {p | Nat.Prime p ∧ Odd p}

#print axioms Cube.charge
#print axioms Cube.blocks
#print axioms Cube.extract
#print axioms Cube.bound
#print axioms Cube.Plan.select
#print axioms setup
#print axioms Schedule.uniqueForced
#print axioms Schedule.guarantee
#print axioms Schedule.individual
#print axioms Schedule.loss_count
#print axioms Schedule.localBound
#print axioms Schedule.keepEnd
#print axioms Schedule.represent
#print axioms thin

end RecurrentBasis
