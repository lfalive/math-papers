import OModels
import OExtend
import OZero

namespace PrimeLaw.OddPairs

variable {f g : ℕ → ℂ}

def Agrees (f g : ℕ → ℂ) : Prop := ∀ n : ℕ, 0 < n → f n = g n

lemma identify (F : Law f) (G : Law g) (h2 : f 2 = g 2) (h3 : f 3 = g 3)
    (nz : g 2 ≠ 0 ∨ g 4 ≠ 0) (hu : ∀ u : ℕ, u%2=1 → g u ≠ 0) : Agrees f g := by
  classical
  exact Match.agree (b:=decide (g 2 = 0)) ⟨F,G,h2,h3,nz,hu,by simp⟩

/-- There are three non-degenerate models, one of them a family.
    The remaining freedom is a zero-support condition. -/
theorem classification (F : Law f) :
    Agrees f sq ∨ (∃ c, Agrees f (flat c)) ∨ Agrees f exotic ∨ Degenerate f := by
  obtain ⟨_,_,_,h⟩ := initial F
  rcases h with h|⟨h2,h3⟩|⟨h2,h3⟩|⟨h2,h3⟩
  · refine .inr (.inl ⟨f 2,identify F (flat_law _) (by norm_num [flat])
      (by norm_num [flat,h]) ?_ (fun u hu => by simp [flat,hu])⟩)
    by_cases hz : f 2 = 0
    · exact .inr (by norm_num [flat,hz])
    exact .inl (by norm_num [flat,hz])
  · exact .inr (.inr (.inr (degenerate F h2 h3)))
  · refine .inl (identify F square_law (by norm_num [sq,h2]) (by norm_num [sq,h3])
      (.inl (by norm_num [sq])) ?_)
    intro u hu
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega : u ≠ 0))
  · refine .inr (.inr (.inl (identify F exotic_law (by norm_num [exotic,mark,h2])
      (by norm_num [exotic,mark,h3]) (.inl (by norm_num [exotic,mark])) ?_)))
    intro u _
    unfold exotic mark
    split_ifs <;> norm_num

lemma Agrees.pair (h : Agrees f g) (G : Law g)
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (ho : 2 < q) (ht : q < p) :
    f (p+q) + f (p-q) = 2*f p + 2*f q := by
  rw [h (p+q) (by omega),h (p-q) (by omega),h p hp.pos,h q hq.pos]
  exact G.pair p q hp hq ho ht

theorem strict_iff (h1 : f 1 = 1) (hm : ∀ a b : ℕ, a.Coprime b → f (a*b) = f a * f b) :
    (∀ p q : ℕ, p.Prime → q.Prime → 2 < q → q < p →
        f (p+q) + f (p-q) = 2*f p + 2*f q) ↔
      Agrees f sq ∨ (∃ c, Agrees f (flat c)) ∨ Agrees f exotic ∨ Degenerate f := by
  refine ⟨fun h => classification ⟨h1,hm,h⟩,?_⟩
  rintro (h|⟨c,h⟩|h|h)
  · exact h.pair square_law
  · exact h.pair (flat_law _)
  · exact h.pair exotic_law
  · exact h.pair hm

theorem one_diagonal (F : Law f) (h0 : f 0 = 0)
    (hd : ∃ p : ℕ, p.Prime ∧ 2 < p ∧ f (p+p) + f 0 = 2*f p + 2*f p) :
    Agrees f sq ∨ Agrees f (flat 4) ∨ Degenerate f := by
  obtain ⟨p,hp,ho,he⟩ := hd
  have hu := hp.eq_two_or_odd.resolve_left (by omega)
  rw [← two_mul, F.mult 2 p (two_coprime _ hu),h0] at he
  have hz : (f 2 - 4)*f p = 0 := by linear_combination he
  rcases classification F with h|⟨c,h⟩|h|h
  · exact .inl h
  · rw [h 2 (by decide),h p hp.pos,flat_odd c hu] at hz
    norm_num [flat] at hz
    have hc := sub_eq_zero.mp hz
    exact .inr (.inl (hc ▸ h))
  · rw [h 2 (by decide),h p hp.pos] at hz
    by_cases ht : 3 ∣ p <;> norm_num [exotic,mark,ht,show ¬ 2 ∣ p by omega] at hz
  · exact .inr (.inr h)

theorem all_iff (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hm : ∀ a b : ℕ, a.Coprime b → f (a*b) = f a * f b) :
    (∀ p q : ℕ, p.Prime → q.Prime → 2 < q → q ≤ p →
        f (p+q) + f (p-q) = 2*f p + 2*f q) ↔
      Agrees f sq ∨ Agrees f (flat 4) ∨ Degenerate f := by
  constructor
  · intro h
    exact one_diagonal ⟨h1,hm,fun p q hp hq ho ht => h p q hp hq ho ht.le⟩ h0
      ⟨3,Nat.prime_three,by decide,h 3 3 Nat.prime_three Nat.prime_three (by decide) le_rfl⟩
  intro h p q hp hq ho ht
  rcases ht.eq_or_lt with rfl|lt
  · have hu := hq.eq_two_or_odd.resolve_left (by omega)
    rw [Nat.sub_self,h0,← two_mul,hm 2 _ (two_coprime _ hu)]
    rcases h with h|h|h
    · rw [h 2 (by decide)]; norm_num [sq]; ring
    · rw [h 2 (by decide)]; norm_num [flat]; ring
    · rw [h.2.1 _ hq ho]; ring
  · apply (strict_iff h1 hm).mpr _ p q hp hq ho lt
    rcases h with h|h|h
    · exact .inl h
    · exact .inr (.inl ⟨4,h⟩)
    · exact .inr (.inr (.inr h))

end PrimeLaw.OddPairs
