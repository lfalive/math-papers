import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-! Strict prime parallelograms. Values at zero are not used. -/

namespace PrimeLaw

structure Strict (f : ℕ → ℂ) : Prop where
  unit : f 1 = 1
  mult : ∀ a b : ℕ, a.Coprime b → f (a*b) = f a * f b
  pair : ∀ p q : ℕ, p.Prime → q.Prime → q < p →
    f (p+q) + f (p-q) = 2 * f p + 2 * f q

def sq (n : ℕ) : ℂ := (n : ℂ)^2

def side (n : ℕ) : ℂ :=
  if n % 2 = 1 then 1 else if n % 4 = 0 then 4 else 0

theorem standard : Strict sq := by
  refine ⟨by simp [sq], ?_, ?_⟩
  · intro a b _
    simp [sq, mul_pow]
  · intro p q _ _ h
    simp only [sq, Nat.cast_add, Nat.cast_sub h.le]
    ring

lemma side_odd {n : ℕ} (h : n % 2 = 1) : side n = 1 := by simp [side, h]

lemma side_mul {a b : ℕ} (h : a % 2 = 1) : side (a*b) = side b := by
  have hi : (a*b)%2 = 1 ↔ b%2 = 1 := by rw [Nat.mul_mod, h]; simp
  have hj : (a*b)%4 = 0 ↔ b%4 = 0 := by
    have r : a%4 = 1 ∨ a%4 = 3 := by omega
    rw [Nat.mul_mod]
    rcases r with ha | ha <;> rw [ha] <;> omega
  simp only [side, hi, hj]

theorem second : Strict side := by
  refine ⟨by norm_num [side], ?_, ?_⟩
  · intro a b hab
    by_cases ha : a%2 = 1
    · rw [side_odd ha, side_mul ha, one_mul]
    have hb : b%2 = 1 := by
      by_contra h
      have : 2 ∣ a.gcd b := Nat.dvd_gcd (by omega) (by omega)
      rw [hab.gcd_eq_one] at this
      omega
    rw [mul_comm, side_odd hb, side_mul hb, mul_one]
  · intro p q hp hq h
    have hp2 := hq.two_le
    have a := hp.eq_two_or_odd.resolve_left (by omega)
    rw [side_odd a]
    rcases hq.eq_two_or_odd with rfl | b
    · rw [side_odd (n:=p+2) (by omega), side_odd (n:=p-2) (by omega)]
      norm_num [side]
    rw [side_odd b]
    have h₁ : (p+q)%2 ≠ 1 := by omega
    have h₂ : (p-q)%2 ≠ 1 := by omega
    by_cases h₃ : (p+q)%4 = 0
    · have h₄ : (p-q)%4 ≠ 0 := by omega
      norm_num [side, h₁, h₂, h₃, h₄]
    · have h₄ : (p-q)%4 = 0 := by omega
      norm_num [side, h₁, h₂, h₃, h₄]

variable {f g : ℕ → ℂ}

theorem initial (F : Strict f) :
    f 3 = 2 * f 2 + 1 ∧ (f 2 = 0 ∨ f 2 = 4) := by
  have h0 : f 5 + 1 = 2 * f 3 + 2 * f 2 := by
    have he := F.pair 3 2 (by decide) (by decide) (by decide)
    change f 5 + f 1 = _ at he
    rw [F.unit] at he
    exact he
  have h1 : f 7 + f 3 = 2 * f 5 + 2 * f 2 := by
    have he := F.pair 5 2 (by decide) (by decide) (by decide)
    change f 7 + f 3 = _ at he
    exact he
  have h2 : f 2 * f 5 + f 4 = 2 * f 7 + 2 * f 3 := by
    have he := F.pair 7 3 (by decide) (by decide) (by decide)
    change f 10 + f 4 = _ at he
    rw [F.mult 2 5 (by decide)] at he
    exact he
  have h3 : f 8 + f 2 = 2 * f 5 + 2 * f 3 := by
    have he := F.pair 5 3 (by decide) (by decide) (by decide)
    change f 8 + f 2 = _ at he
    exact he
  have h4 : f 9 + f 5 = 2 * f 7 + 2 * f 2 := by
    have he := F.pair 7 2 (by decide) (by decide) (by decide)
    change f 9 + f 5 = _ at he
    exact he
  have h5 : f 2 * f 7 + f 8 = 2 * f 11 + 2 * f 3 := by
    have he := F.pair 11 3 (by decide) (by decide) (by decide)
    change f 14 + f 8 = _ at he
    rw [F.mult 2 7 (by decide)] at he
    exact he
  have h6 : f 13 + f 9 = 2 * f 11 + 2 * f 2 := by
    have he := F.pair 11 2 (by decide) (by decide) (by decide)
    change f 13 + f 9 = _ at he
    exact he
  have h7 : f 16 + f 2 * f 3 = 2 * f 11 + 2 * f 5 := by
    have he := F.pair 11 5 (by decide) (by decide) (by decide)
    change f 16 + f 6 = _ at he
    rw [F.mult 2 3 (by decide)] at he
    exact he
  have h8 : f 2 * f 9 + f 4 = 2 * f 11 + 2 * f 7 := by
    have he := F.pair 11 7 (by decide) (by decide) (by decide)
    change f 18 + f 4 = _ at he
    rw [F.mult 2 9 (by decide)] at he
    exact he
  have h9 : f 16 + f 2 * f 5 = 2 * f 13 + 2 * f 3 := by
    have he := F.pair 13 3 (by decide) (by decide) (by decide)
    change f 16 + f 10 = _ at he
    rw [F.mult 2 5 (by decide)] at he
    exact he
  have h10 : f 2 * f 9 + f 8 = 2 * f 13 + 2 * f 5 := by
    have he := F.pair 13 5 (by decide) (by decide) (by decide)
    change f 18 + f 8 = _ at he
    rw [F.mult 2 9 (by decide)] at he
    exact he
  have c : f 5 = 2 * f 3 + 2 * f 2 - 1 := by linear_combination h0
  have d : f 7 = 3 * f 3 + 6 * f 2 - 2 := by linear_combination h1 + 2 * c
  have e : f 4 = 2 * f 7 + 2 * f 3 - f 2 * f 5 := by linear_combination h2
  have h : f 8 = 2 * f 5 + 2 * f 3 - f 2 := by linear_combination h3
  have i : f 9 = 2 * f 7 + 2 * f 2 - f 5 := by linear_combination h4
  have j : f 11 = (f 2 * f 7 + f 8 - 2 * f 3)/2 := by linear_combination -h5 / 2
  have k : f 13 = 2 * f 11 + 2 * f 2 - f 9 := by linear_combination h6
  have w : f 16 = 2 * f 11 + 2 * f 5 - f 2 * f 3 := by linear_combination h7
  simp only [w,k,j,i,h,e,d,c] at h8 h9 h10
  have b : f 3 = 2 * f 2 + 1 := by linear_combination h8 + h9 - 3 * h10 / 2
  refine ⟨b, ?_⟩
  rw [b] at h10
  have hz : f 2 * (f 2 - 4) = 0 := by linear_combination -h10 / 4
  simpa only [mul_eq_zero, sub_eq_zero] using hz



lemma atSum (F : Strict f) (G : Strict g) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : q < p) (ep : f p = g p) (eq : f q = g q) (ed : f (p-q) = g (p-q)) :
    f (p+q) = g (p+q) := by
  have h := F.pair p q hp hq hlt
  rw [ep, eq, ed, ← G.pair p q hp hq hlt] at h
  exact add_right_cancel h

lemma atDiff (F : Strict f) (G : Strict g) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : q < p) (ep : f p = g p) (eq : f q = g q) (es : f (p+q) = g (p+q)) :
    f (p-q) = g (p-q) := by
  have h := F.pair p q hp hq hlt
  rw [ep, eq, es, ← G.pair p q hp hq hlt] at h
  exact add_left_cancel h

lemma atLeft (F : Strict f) (G : Strict g) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : q < p) (eq : f q = g q) (es : f (p+q) = g (p+q)) (ed : f (p-q) = g (p-q)) :
    f p = g p := by
  have h := F.pair p q hp hq hlt
  rw [eq, es, ed, G.pair p q hp hq hlt] at h
  exact (mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) (add_right_cancel h)).symm

lemma atMul (F : Strict f) (G : Strict g) {a b : ℕ} (hab : a.Coprime b)
    (ea : f a = g a) (eb : f b = g b) : f (a*b) = g (a*b) := by
  rw [F.mult a b hab, G.mult a b hab, ea, eb]

lemma remove (F : Strict f) (G : Strict g) {a b : ℕ} (hab : a.Coprime b)
    (ea : f a = g a) (ena : g a ≠ 0) (eab : f (a*b) = g (a*b)) : f b = g b := by
  rw [F.mult a b hab, G.mult a b hab, ea] at eab
  exact mul_left_cancel₀ ena eab

theorem seed (F : Strict f) (G : Strict g) (e2 : f 2 = g 2) :
    ∀ n : ℕ, 0 < n → n ≤ 17 → f n = g n := by
  have e1 : f 1 = g 1 := F.unit.trans G.unit.symm
  have e3 : f 3 = g 3 := by rw [(initial F).1, (initial G).1, e2]
  have e5 : f 5 = g 5 := atSum F G (p:=3) (q:=2) (by decide) (by decide) (by decide) e3 e2 e1
  have e7 : f 7 = g 7 := atSum F G (p:=5) (q:=2) (by decide) (by decide) (by decide) e5 e2 e3
  have e10 : f 10 = g 10 := atMul F G (by decide : Nat.Coprime 2 5) e2 e5
  have e4 : f 4 = g 4 := atDiff F G (p:=7) (q:=3) (by decide) (by decide) (by decide) e7 e3 e10
  have e8 : f 8 = g 8 := atSum F G (p:=5) (q:=3) (by decide) (by decide) (by decide) e5 e3 e2
  have e9 : f 9 = g 9 := atSum F G (p:=7) (q:=2) (by decide) (by decide) (by decide) e7 e2 e5
  have e14 : f 14 = g 14 := atMul F G (by decide : Nat.Coprime 2 7) e2 e7
  have e11 : f 11 = g 11 := atLeft F G (p:=11) (q:=3) (by decide) (by decide) (by decide) e3 e14 e8
  have e13 : f 13 = g 13 := atSum F G (p:=11) (q:=2) (by decide) (by decide) (by decide) e11 e2 e9
  have e6 : f 6 = g 6 := atMul F G (by decide : Nat.Coprime 2 3) e2 e3
  have e16 : f 16 = g 16 := atSum F G (p:=11) (q:=5) (by decide) (by decide) (by decide) e11 e5 e6
  have e20 : f 20 = g 20 := atMul F G (by decide : Nat.Coprime 4 5) e4 e5
  have e17 : f 17 = g 17 := atLeft F G (p:=17) (q:=3) (by decide) (by decide) (by decide) e3 e20 e14
  have e12 : f 12 = g 12 := atMul F G (by decide : Nat.Coprime 3 4) e3 e4
  have e15 : f 15 = g 15 := atMul F G (by decide : Nat.Coprime 3 5) e3 e5
  intro n hn ht
  interval_cases n <;> assumption

theorem agreeOnFactors (F : Strict f) (G : Strict g) {m : ℕ} (hm : 0 < m)
    (h : ∀ p e : ℕ, p.Prime → 0 < e → p^e ∣ m → f (p^e) = g (p^e)) :
    f m = g m := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp =>
    by_cases he : e = 0
    · simp [he,F.unit,G.unit]
    exact h p e hp (by omega) dvd_rfl
  | coprime a b ha hb hab l r =>
    exact atMul F G hab (l (by omega) (fun p i hp hi hpi =>
        h p i hp hi (dvd_mul_of_dvd_left hpi b)))
      (r (by omega) (fun p i hp hi hpi => h p i hp hi (dvd_mul_of_dvd_right hpi a)))

end PrimeLaw
