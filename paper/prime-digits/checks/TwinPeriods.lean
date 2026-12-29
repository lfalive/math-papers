import NestedPeriods

namespace MixedRows
noncomputable section

variable {A : ℕ} (S T : System A) (R : ℕ → ℕ → Prop)

def Choice (n x y z : ℕ) : Prop :=
  R n z ∧ z ≡ x [MOD 2^S.depth n] ∧ z ≡ y [MOD 3^T.depth n]

def Supply : Prop :=
  ∀ n, A ≤ n → ∀ x y, (S.depth n ≠ 0 → R (S.prev n) x) →
    (T.depth n ≠ 0 → R (T.prev n) y) → ∃ z, Choice S T R n x y z

def pick (n x y : ℕ) : ℕ := by
  classical
  exact if h : ∃ z, Choice S T R n x y z then h.choose else 0

def seq (n : ℕ) : ℕ :=
  if _h : 0 < n then pick S T R n (seq (S.prev n)) (seq (T.prev n)) else 0
termination_by n
decreasing_by
  · exact Nat.sub_lt _h (S.pos _)
  · exact Nat.sub_lt _h (T.pos _)

theorem seq_spec (hA : 0 < A) (h : Supply S T R) (n : ℕ) (hn : A ≤ n) :
    Choice S T R n (seq S T R (S.prev n)) (seq S T R (T.prev n)) (seq S T R n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have ex := h n hn (seq S T R (S.prev n)) (seq S T R (T.prev n))
      (fun hd => (ih _ (S.prev_lt hd) (S.prev_ge hd)).1)
      (fun hd => (ih _ (T.prev_lt hd) (T.prev_ge hd)).1)
    conv_rhs => rw [seq, dite_eq_left (by omega), pick, dite_eq_left ex]
    exact ex.choose_spec

theorem coherent (hA : 0 < A) (h : Supply S T R) :
    ∃ f : ℕ → ℕ, (∀ n, A ≤ n → R n (f n)) ∧
      ∀ n m j, A ≤ n → A ≤ m →
      (n ≡ m [MOD S.period j] → f n ≡ f m [MOD 2^j]) ∧
      (n ≡ m [MOD T.period j] → f n ≡ f m [MOD 3^j]) := by
  let f := seq S T R
  have H := seq_spec S T R hA h
  refine ⟨f,fun n hn => (H n hn).1,?_⟩
  intro n m j hn hm
  exact ⟨S.allPairs f 2 (fun x hx _ => (H x hx).2.1) n m j hn hm,
    T.allPairs f 3 (fun x hx _ => (H x hx).2.2) n m j hn hm⟩

end
end MixedRows
#print axioms MixedRows.seq_spec
#print axioms MixedRows.coherent
