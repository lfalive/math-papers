import Mathlib

namespace MixedRows

structure System (A : ℕ) where
  period : ℕ → ℕ
  depth : ℕ → ℕ
  pos (j : ℕ) : 0 < period j
  nested {j k : ℕ} : j ≤ k → period j ∣ period k
  available {n j : ℕ} : A + period j ≤ n → j ≤ depth n
  back {n : ℕ} : depth n ≠ 0 → A + period (depth n) ≤ n

variable {A : ℕ}

def System.prev (S : System A) (n : ℕ) := n - S.period (S.depth n)

theorem System.prev_lt (S : System A) {n : ℕ} (hn : S.depth n ≠ 0) :
    S.prev n < n := by
  have := S.back hn
  have := S.pos (S.depth n)
  unfold prev
  omega

theorem System.prev_ge (S : System A) {n : ℕ} (hn : S.depth n ≠ 0) :
    A ≤ S.prev n := by
  have := S.back hn
  unfold prev
  omega

theorem System.allPairs (S : System A) (f : ℕ → ℕ) (b : ℕ)
    (step : ∀ n, A ≤ n → S.depth n ≠ 0 →
      f n ≡ f (S.prev n) [MOD b^(S.depth n)])
    (n m j : ℕ) (hn : A ≤ n) (hm : A ≤ m)
    (he : n ≡ m [MOD S.period j]) : f n ≡ f m [MOD b^j] := by
  by_cases h0 : j = 0
  · simp [h0, Nat.ModEq, Nat.mod_one]
  suffices h : ∀ B u v : ℕ, u+v < B → A ≤ u → A ≤ v →
      u ≡ v [MOD S.period j] → f u ≡ f v [MOD b^j] by
    exact h (n+m+1) n m (by omega) hn hm he
  intro B
  induction B with
  | zero => intros; omega
  | succ B ih =>
    have reduce (u v : ℕ) (hl : u+v < B+1) (hu : A ≤ u) (huv : u < v)
        (h : u ≡ v [MOD S.period j]) : f u ≡ f v [MOD b^j] := by
      have hd := (Nat.modEq_iff_dvd' huv.le).mp h
      have hp := Nat.le_of_dvd (by omega : 0 < v-u) hd
      have hj := S.available (n := v) (j := j) (by omega)
      have hk : S.depth v ≠ 0 := by omega
      have hv : S.prev v ≡ v [MOD S.period j] := by
        have hx := S.back hk
        unfold prev
        rw [Nat.modEq_iff_dvd' (by omega), Nat.sub_sub_self (by omega)]
        exact S.nested hj
      exact (ih u (S.prev v) (by have := S.prev_lt hk; omega) hu
        (S.prev_ge hk) (h.trans hv.symm)).trans
        ((step v (by omega) hk).of_dvd (Nat.pow_dvd_pow b hj)).symm
    intro u v hl hu hv h
    rcases lt_trichotomy u v with h'|h'|h'
    · exact reduce u v hl hu h' h
    · subst u; exact Nat.ModEq.refl _
    · exact (reduce v u (by omega) hv h' h.symm).symm

def quadratic (A b C : ℕ) (hb : 1 < b) (hC : 0 < C) : System A where
  period j := b^(j^2*C)
  depth n := Nat.sqrt (Nat.log b (n-A)/C)
  pos j := pow_pos (by omega) _
  nested := by
    intro j k hj
    exact Nat.pow_dvd_pow b (Nat.mul_le_mul_right C (Nat.pow_le_pow_left hj 2))
  available := by
    intro n j hj
    apply Nat.le_sqrt'.mpr
    apply (Nat.le_div_iff_mul_le hC).mpr
    exact Nat.le_log_of_pow_le hb (by omega)
  back := by
    intro n hd
    have hn : n-A ≠ 0 := by
      intro he
      simp [he] at hd
    have hj := (Nat.le_div_iff_mul_le hC).mp (Nat.sqrt_le' (Nat.log b (n-A)/C))
    have hs := (Nat.pow_le_pow_right (by omega : 0 < b) hj).trans (Nat.pow_log_le_self b hn)
    omega

end MixedRows
#print axioms MixedRows.quadratic
#print axioms MixedRows.System.allPairs
