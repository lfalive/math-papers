import OClass

/-! The role of the single pair (3,2). -/
namespace PrimeLaw.OddPairs

variable {f : ℕ → ℂ}

lemma Agrees.strict (h : Agrees f sq ∨ Agrees f side) (F : Law f) : Strict f := by
  refine ⟨F.unit,F.mult,?_⟩
  intro p q hp hq ht
  have := hq.pos
  rcases h with h|h
  · rw [h _ (show 0 < p+q by omega),h _ (show 0 < p-q by omega),h _ hp.pos,h _ hq.pos]
    exact standard.pair p q hp hq ht
  · rw [h _ (show 0 < p+q by omega),h _ (show 0 < p-q by omega),h _ hp.pos,h _ hq.pos]
    exact second.pair p q hp hq ht

theorem single_pair (F : Law f) : Strict f ↔ f 5 + f 1 = 2*f 3 + 2*f 2 := by
  refine ⟨fun H => H.pair 3 2 (by decide) (by decide) (by decide),?_⟩
  intro he
  rw [F.unit] at he
  apply Agrees.strict _ F
  rcases classification F with h|⟨c,h⟩|h|h
  · exact .inl h
  · rw [h 5 (by decide),h 3 (by decide),h 2 (by decide)] at he
    norm_num [flat] at he
    have hc : c = 0 := he
    right
    intro n hn
    rw [h _ hn,hc]
    simp [flat,side]
  · rw [h 5 (by decide),h 3 (by decide),h 2 (by decide)] at he
    norm_num [exotic,mark] at he
  · rw [h.1,h.2.1 3 (by decide) (by decide),h.2.1 5 (by decide) (by decide)] at he
    norm_num at he

theorem single_and_diagonal (F : Law f) (h0 : f 0 = 0)
    (he : f 5 + f 1 = 2*f 3 + 2*f 2)
    (hd : ∃ p : ℕ, p.Prime ∧ f (p+p) + f 0 = 2*f p + 2*f p) :
    ∀ n : ℕ, f n = (n:ℂ)^2 :=
  with_one_diagonal ((single_pair F).mpr he) h0 hd

theorem exotic_except (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (ht : q < p)
    (hne : (p,q) ≠ (3,2)) :
    exotic (p+q) + exotic (p-q) = 2*exotic p + 2*exotic q := by
  by_cases ho : 2 < q
  · exact exotic_law.pair p q hp hq ho ht
  have h2 : q = 2 := by have := hq.two_le; omega
  subst q
  have hp3 : p ≠ 3 := by rintro rfl;exact hne rfl
  have ha := hp.eq_two_or_odd.resolve_left (by omega)
  have hb : ¬ 3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hc : p%3=1 ∨ p%3=2 := by omega
  have he : ¬2 ∣ p+2 := by omega
  have hf : ¬2 ∣ p-2 := by omega
  have hg : ¬2 ∣ p := by omega
  norm_num [exotic,mark,he,hf,hg,hb]
  split_ifs <;> rcases hc with h|h <;> first | omega | norm_num

theorem exotic_fails : ¬ Strict exotic := by
  intro h
  have := (single_pair exotic_law).mp h
  norm_num [exotic,mark] at this

def unitOnly (n : ℕ) : ℂ := if n = 1 then 1 else 0

theorem unit_counterexample :
    unitOnly 0 = 0 ∧ unitOnly 1 = 1 ∧
    (∀ a b : ℕ, unitOnly (a*b) = unitOnly a * unitOnly b) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → q ≤ p → (p,q) ≠ (3,2) →
      unitOnly (p+q) + unitOnly (p-q) = 2*unitOnly p + 2*unitOnly q) ∧
    unitOnly 5 + unitOnly 1 ≠ 2*unitOnly 3 + 2*unitOnly 2 := by
  refine ⟨by simp [unitOnly],by simp [unitOnly],?_,?_,by norm_num [unitOnly]⟩
  · intro a b
    by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> simp [unitOnly,ha,hb]
  intro p q hp hq ht h
  have h1 := hp.two_le
  have h2 := hq.two_le
  have hd : p-q ≠ 1 := by
    intro he
    have h3 := hp.eq_two_or_odd.resolve_left (by omega)
    have h4 := hq.eq_two_or_odd
    apply h
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  simp [unitOnly,hd,show p+q≠1 by omega,hp.ne_one,hq.ne_one]

end PrimeLaw.OddPairs
