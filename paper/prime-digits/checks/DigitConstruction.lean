import DigitRule

namespace DigitRows

noncomputable section

def Before (f : ℕ → ℕ) (n i : ℕ) := if i < n then f i else 0

def Match (A C D : ℕ) (s t : Table) (f : ℕ → ℕ) (n p : ℕ) : Prop :=
  (∀ i, ¬early 2 D i n → digit 2 i p = requested A 2 C D s f i n) ∧
  (∀ i, ¬early 3 D i n → digit 3 i p = requested A 3 C D t f i n)

variable (A C D : ℕ) (s t : Table) (R : (ℕ → ℕ) → ℕ → ℕ → Prop)

def Supply : Prop :=
  ∀ n, A ≤ n → ∀ g : ℕ → ℕ, ∃ p, R g n p ∧ Match A C D s t g n p

def takeOne (n : ℕ) (g : ℕ → ℕ) : ℕ := by
  classical
  exact if h : ∃ p, R g n p ∧ Match A C D s t g n p then h.choose else 0

def chooseRow (n : ℕ) : ℕ :=
  takeOne A C D s t R n fun i => if _h : i < n then chooseRow i else 0
termination_by n

theorem selected (hs : Supply A C D s t R) (n : ℕ) (hn : A ≤ n) :
    let f := chooseRow A C D s t R
    R (Before f n) n (f n) ∧ Match A C D s t (Before f n) n (f n) := by
  let f := chooseRow A C D s t R
  have h := hs n hn (Before f n)
  have e : f n = h.choose := by
    change chooseRow A C D s t R n = _
    rw [chooseRow]
    change takeOne A C D s t R n (Before f n) = _
    rw [takeOne, dite_eq_left h]
  change R (Before f n) n (f n) ∧ Match A C D s t (Before f n) n (f n)
  rw [e]
  exact h.choose_spec

theorem prior (b i n : ℕ) (f : ℕ → ℕ) (hn : A ≤ n) (hi : ¬early b D i n) :
    requested A b C D s (Before f n) i n = requested A b C D s f i n := by
  simp only [requested]
  split
  · rename_i he
    have hj : first A b C i n < n :=
      lt_of_le_of_ne (earliest hn) (by intro h; rw [h] at he; contradiction)
    simp [Before, hj]
  · rfl

theorem simultaneous (hd : D ≤ C) (hs : Supply A C D s t R) :
    ∃ f : ℕ → ℕ, (∀ n, A ≤ n → R (Before f n) n (f n)) ∧
      ∀ n m j, A ≤ n → A ≤ m →
        (n ≡ m [MOD 2^(C*j)] → f n ≡ f m [MOD 2^j]) ∧
        (n ≡ m [MOD 3^(C*j)] → f n ≡ f m [MOD 3^j]) := by
  let f := chooseRow A C D s t R
  have h := selected A C D s t R hs
  have h2 : Assigned A 2 C D s f := by
    intro n hn i hi
    exact ((h n hn).2.1 i hi).trans (prior A C D s 2 i n f hn hi)
  have h3 : Assigned A 3 C D t f := by
    intro n hn i hi
    exact ((h n hn).2.2 i hi).trans (prior A C D t 3 i n f hn hi)
  refine ⟨f, fun n hn => (h n hn).1, ?_⟩
  intro n m j hn hm
  exact ⟨h2.coherent (by decide) hd hn hm, h3.coherent (by decide) hd hn hm⟩

end
end DigitRows

#print axioms DigitRows.selected
#print axioms DigitRows.prior
#print axioms DigitRows.simultaneous
