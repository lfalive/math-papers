import RepairTrials

namespace RecurrentBasis.Repair

theorem thin {A D : Set ℕ} (hd : D ⊆ A) (hs : Supply A D) (hr : Room A D) (P : ℕ) :
    ∃ B ⊆ A, D ⊆ B ∧ (∀ x ∈ A, x ≤ P → x ∈ B) ∧
      (∀ n, Even n → (Sum A n ↔ Sum B n)) ∧
      (∃ M : ℕ, ∀ n ≥ M, Even n → Sum B n) ∧ Joint B := by
  obtain ⟨M,h,q,hP,hg⟩ := setup hd hs hr P
  obtain ⟨b,hb⟩ := hg.plan.select
  refine ⟨kept A D M h q b,inheritChoice,hg.includeAll,?_,?_,⟨M,fun _ => hg.represent hb⟩,q,?_⟩
  · exact fun x hx hle => hg.guarantee hx (.inr (.inl (hle.trans hP)))
  · intro n he
    constructor
    · intro ht
      rcases le_total n M with hn|hn
      · exact hg.prefixSum hn ht
      exact hg.represent hb hn he
    rintro ⟨x,hx,y,hy,heq⟩
    exact ⟨x,inheritChoice hx,y,inheritChoice hy,heq⟩
  intro u
  obtain ⟨J,hJ⟩ := hg.tend u
  refine ⟨J+M+10,fun k hk => ?_⟩
  have hk' : M+10 ≤ k := by omega
  have hi := hg.key k hk'
  exact ⟨hg.keyChosen hk',hi.lo,hi.hi,fun p hp hp' hpu =>
    hg.individual hk' hp' (hpu.trans (hJ k (by omega))) hp⟩

#print axioms slow
#print axioms setup
#print axioms Schedule.forcedSize
#print axioms Schedule.blockedSize
#print axioms Schedule.individual
#print axioms Schedule.includeAll
#print axioms Schedule.cost
#print axioms Schedule.represent
#print axioms thin

end RecurrentBasis.Repair
