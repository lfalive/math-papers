import TwinPeriods

namespace MixedRows

variable {A : ℕ} (S T : System A) (R : ℕ → ℕ → Prop)

def admissible (n p : ℕ) : Prop := p%2 ≠ 0 ∧ p%3 ≠ 0 ∧ p%3 ≠ (2*n)%3

def Classes : Prop := ∀ n, A ≤ n → ∀ c,
    (S.depth n ≠ 0 → c%2 ≠ 0) → (T.depth n ≠ 0 → c%3 ≠ 0 ∧ c%3 ≠ (2*n)%3) →
    ∃ p, R n p ∧ p ≡ c [MOD 2^S.depth n * 3^T.depth n]

theorem liftClasses (hr : ∀ n p, A ≤ n → R n p → admissible n p)
    (ht : ∀ j, j ≠ 0 → 3 ∣ T.period j)
    (hc : Classes S T R) : Supply S T R := by
  intro n hn x y hx hy
  have hcop : (2^S.depth n).Coprime (3^T.depth n) :=
    Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
  let c := Nat.chineseRemainder hcop x y
  have h2 (hj : S.depth n ≠ 0) : c.val%2 ≠ 0 := by
    have he := Nat.ModEq.of_dvd (dvd_pow_self 2 hj) c.property.1
    change c.val%2 = x%2 at he
    exact fun heq => (hr _ _ (S.prev_ge hj) (hx hj)).1 (he.symm.trans heq)
  have h3 (hk : T.depth n ≠ 0) : c.val%3 ≠ 0 ∧ c.val%3 ≠ (2*n)%3 := by
    have he := Nat.ModEq.of_dvd (dvd_pow_self 3 hk) c.property.2
    have hv : T.prev n ≡ n [MOD 3] := by
      have := T.back hk
      unfold System.prev
      rw [Nat.modEq_iff_dvd' (by omega),Nat.sub_sub_self (by omega)]
      exact ht _ hk
    have hleft := (hr _ _ (T.prev_ge hk) (hy hk)).2
    change c.val%3 = y%3 at he
    have hmul : (2*T.prev n)%3 = (2*n)%3 := hv.mul_left 2
    rw [he,← hmul]
    exact hleft
  obtain ⟨p,hp,he⟩ := hc n hn c.val h2 h3
  exact ⟨p,hp,((Nat.ModEq.of_dvd (dvd_mul_right _ _) he).trans c.property.1),
    ((Nat.ModEq.of_dvd (dvd_mul_left _ _) he).trans c.property.2)⟩

theorem joint (hA : 0 < A) {C : ℕ} (hC : 0 < C)
    (hr : ∀ n p, A ≤ n → R n p → admissible n p)
    (hc : Classes (quadratic A 2 C (by decide) hC) (quadratic A 3 C (by decide) hC) R) :
    ∃ f : ℕ → ℕ, (∀ n, A ≤ n → R n (f n)) ∧
    ∀ n m j, A ≤ n → A ≤ m →
      (n ≡ m [MOD 2^(j^2*C)] → f n ≡ f m [MOD 2^j]) ∧
      (n ≡ m [MOD 3^(j^2*C)] → f n ≡ f m [MOD 3^j]) := by
  apply coherent (quadratic A 2 C (by decide) hC) (quadratic A 3 C (by decide) hC) R hA
  apply liftClasses _ _ _ hr _ hc
  intro j hj
  exact dvd_pow_self 3 (by positivity : j^2*C ≠ 0)

end MixedRows
#print axioms MixedRows.liftClasses
#print axioms MixedRows.joint
