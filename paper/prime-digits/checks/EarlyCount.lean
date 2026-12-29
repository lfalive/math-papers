import DigitRule

namespace DigitRows

def affected (A X b C D i : ℕ) : Finset ℕ :=
  (Finset.range X).filter fun n => A ≤ n ∧ ¬early b D i n ∧ early b D i (first A b C i n)

theorem initialBox (A X b C D i : ℕ) :
    (affected A X b C D i).card ≤ (X / period b C i + 1) * b^(D*(i+1)) := by
  let P := period b C i
  let T := b^(D*(i+1))
  let enc := fun n : ℕ => ((n-A)/P,(n-A)%P)
  have henc (n : ℕ) (hn : n ∈ affected A X b C D i) :
      enc n ∈ (Finset.range (X/P+1)) ×ˢ (Finset.range T) := by
    obtain ⟨hs,_,_,hh⟩ := Finset.mem_filter.mp hn
    have hv := Nat.div_le_div_right (c := P)
      ((Nat.sub_le n A).trans (Finset.mem_range.mp hs).le)
    change A+(n-A)%P < T at hh
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by exact Nat.lt_succ_of_le hv),Finset.mem_range.mpr (by change (n-A)%P < T; omega)⟩
  have hin : Set.InjOn enc (↑(affected A X b C D i) : Set ℕ) := by
    intro n hn m hm he
    obtain ⟨_,hn',_⟩ := Finset.mem_filter.mp hn
    obtain ⟨_,hm',_⟩ := Finset.mem_filter.mp hm
    have h₁ : (n-A)/P = (m-A)/P := congrArg Prod.fst he
    have h₂ : (n-A)%P = (m-A)%P := congrArg Prod.snd he
    have h₃ := Nat.div_add_mod (n-A) P
    rw [h₁,h₂,Nat.div_add_mod] at h₃
    omega
  simpa [P,T] using Finset.card_le_card_of_injOn enc henc hin

theorem exceptional (A X b C D i : ℕ) (hd : D ≤ C) :
    (affected A X b C D i).card * b^((C-D)*(i+1)) ≤ 2*X := by
  by_cases hx : period b C i ≤ X
  · apply le_trans (Nat.mul_le_mul_right _ (initialBox A X b C D i))
    rw [mul_assoc,←pow_add,←add_mul, Nat.add_sub_of_le hd]
    change (X / period b C i + 1)*period b C i ≤ _
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self X (period b C i)
    omega
  have h : affected A X b C D i = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro n hn
    obtain ⟨hh,ha,he,he'⟩ := Finset.mem_filter.mp hn
    have hm : n-A < period b C i :=
      lt_of_le_of_lt (Nat.sub_le _ _) ((Finset.mem_range.mp hh).trans (by omega))
    rw [first, Nat.mod_eq_of_lt hm,Nat.add_sub_of_le ha] at he'
    contradiction
  simp [h]

end DigitRows
#print axioms DigitRows.initialBox
#print axioms DigitRows.exceptional
