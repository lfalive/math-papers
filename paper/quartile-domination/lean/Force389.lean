import Transversal389
open Finset
namespace WoW389.Pack
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
variable {J : Finset X} {P D : Finset Y} {N : Y → Finset X} {k b : ℕ}

variable {E : X → Finset Y} {F : Finset Y}

def mass (J : Finset X) (E : X → Finset Y) (k : ℕ) := ∑ x ∈ J, min k (E x).card

omit [DecidableEq X] [DecidableEq Y] in
theorem mass_bound (J : Finset X) (E : X → Finset Y) (k : ℕ) : mass J E k ≤ J.card*k :=
  (sum_le_sum (s := J) (fun x _ => min_le_left k (E x).card)).trans (by simp)

theorem compulsory (hs : F ⊆ P) (ht : ∀ x ∈ J, E x ⊆ P) (hne : ∀ x ∈ J, (E x).Nonempty)
    (hk : 0 < k) :
    ∃ C ⊆ P \ F, hitsAll J E (C ∪ F) ∧
      2*mass J E k + 2*F.card + 3*k*C.card ≤ 3*k*J.card + 2*P.card := by
  let K := J.filter fun x => Disjoint (E x) F
  have hsub : K ⊆ J := filter_subset _ _
  have hh : ∀ x ∈ K, E x ⊆ P \ F := by
    intro x hx v hv
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨ht _ hx hv,disjoint_left.mp hd hv⟩
  have hit : hitsAll K E (P \ F) := by
    intro x hx
    obtain ⟨v,hv⟩ := hne x (hsub hx)
    exact ⟨v,hh _ hx hv,hv⟩
  obtain ⟨C,hc,hC,hb⟩ := clipped hit hk
  refine ⟨C,hc,?_,?_⟩
  · intro x hx
    by_cases hd : Disjoint (E x) F
    · obtain ⟨v,hv,he⟩ := hC x (mem_filter.mpr ⟨hx,hd⟩)
      exact ⟨v,mem_union_left _ hv,he⟩
    · obtain ⟨v,hv,hf⟩ := not_disjoint_iff.mp hd
      exact ⟨v,mem_union_right _ hf,hv⟩
  · have hz : (∑ x ∈ K, min k (E x ∩ (P \ F)).card) = mass K E k := by
      apply sum_congr rfl
      intro x hx
      rw [inter_eq_left.mpr (hh x hx)]
    rw [hz,card_sdiff_of_subset hs] at hb
    have ha : mass (J \ K) E k + mass K E k = mass J E k := sum_sdiff hsub
    have he := mass_bound (J \ K) E k
    rw [mul_comm] at he
    have h₁ := card_le_card hs
    have h₂ := card_le_card hsub
    have hh' : k*(J \ K).card+k*K.card=k*J.card := by
      rw [← mul_add,card_sdiff_of_subset hsub,Nat.sub_add_cancel h₂]
    simp only [mul_assoc] at hb ⊢
    omega
end WoW389.Pack
#print axioms WoW389.Pack.compulsory
