import PrivateDirectional
import PrivateBasis

namespace RecurrentBasis.Wide

def Joint (B : Set ℕ) : Prop :=
  ∃ q : ℕ → ℕ, ∀ u : ℕ, ∃ K : ℕ, ∀ k ≥ K,
    q k ∈ B ∧ 2^k ≤ q k ∧ q k+k < 2^(k+1) ∧ 2^(k+1)+16*q k ≤ 16*q (k+1) ∧
    ∀ p ∈ B, 0 < p → p ≤ u →
      p < q k ∧ 2^k < p+q k ∧ p+q k < 2^(k+1) ∧ Only B p (p+q k)

theorem thin {A : Set ℕ} (ha : Abundant A) (P : ℕ) :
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
  exact ⟨hs.keyChosen hk',hi.lo,hi.hi,hs.gap hk' (by omega),fun p hp hp' hpu =>
    hs.individual hk' hp' (hpu.trans (hJ k (by omega))) hp⟩

#print axioms RecurrentBasis.Cube.uneven
#print axioms middle
#print axioms good
#print axioms setup
#print axioms Schedule.gap
#print axioms Schedule.uniqueForced
#print axioms Schedule.erased_count
#print axioms Schedule.cost
#print axioms Schedule.enough
#print axioms Schedule.represent
#print axioms thin

end RecurrentBasis.Wide
