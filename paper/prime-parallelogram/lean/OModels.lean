import OStart

namespace PrimeLaw.OddPairs

def flat (c : ℂ) (n : ℕ) : ℂ :=
  if n % 2 = 1 then 1 else if n % 4 = 0 then 4-c else c

def mark (r n : ℕ) : ℂ := if r ∣ n then -(r:ℂ) else 1
def exotic (n : ℕ) : ℂ := mark 2 n * mark 3 n

lemma square_law : Law sq :=
  ⟨standard.unit,standard.mult, fun p q hp hq _ h => standard.pair p q hp hq h⟩

variable (c : ℂ)
lemma flat_odd {n : ℕ} (h : n % 2 = 1) : flat c n = 1 := by simp [flat, h]

lemma flat_mul {a b : ℕ} (h : a % 2 = 1) : flat c (a*b) = flat c b := by
  have hi : (a*b)%2 = 1 ↔ b%2 = 1 := by rw [Nat.mul_mod, h]; simp
  have hj : (a*b)%4 = 0 ↔ b%4 = 0 := by
    have r : a%4 = 1 ∨ a%4 = 3 := by omega
    rw [Nat.mul_mod]
    rcases r with ha | ha <;> rw [ha] <;> omega
  simp only [flat, hi, hj]

theorem flat_law : Law (flat c) := by
  refine ⟨by norm_num [flat], ?_, ?_⟩
  · intro a b hab
    by_cases ha : a%2 = 1
    · rw [flat_odd c ha, flat_mul c ha, one_mul]
    have hb : b%2 = 1 := by
      by_contra h
      have : 2 ∣ a.gcd b := Nat.dvd_gcd (by omega) (by omega)
      rw [hab.gcd_eq_one] at this
      omega
    rw [mul_comm, flat_odd c hb, flat_mul c hb, mul_one]
  · intro p q hp hq ho h
    have a := hp.eq_two_or_odd.resolve_left (by omega)
    have b := hq.eq_two_or_odd.resolve_left (by omega)
    have h₁ : (p+q)%2 ≠ 1 := by omega
    have h₂ : (p-q)%2 ≠ 1 := by omega
    by_cases h₃ : (p+q)%4 = 0
    · have h₄ : (p-q)%4 ≠ 0 := by omega
      norm_num [flat,a,b,h₁,h₂,h₃,h₄]
    · have h₄ : (p-q)%4 = 0 := by omega
      norm_num [flat,a,b,h₁,h₂,h₃,h₄]

lemma mark_mul {r a b : ℕ} (hr : r.Prime) (hab : a.Coprime b) :
    mark r (a*b) = mark r a * mark r b := by
  by_cases h : r ∣ a
  · have hb : ¬ r ∣ b := hr.coprime_iff_not_dvd.mp (hab.of_dvd_left h)
    simp [mark,h,hb,hr.dvd_mul]
  · simp [mark,h,hr.dvd_mul]

theorem exotic_law : Law exotic := by
  refine ⟨by norm_num [exotic,mark], ?_, ?_⟩
  · intro a b h
    unfold exotic
    rw [mark_mul Nat.prime_two h,mark_mul Nat.prime_three h]
    ring
  intro p q hp hq ho h
  have h₁ := hp.eq_two_or_odd.resolve_left (by omega)
  have h₂ := hq.eq_two_or_odd.resolve_left (by omega)
  have h₃ : ¬ 3 ∣ p := fun hd =>
    (ne_of_lt (show 3 < p by omega)) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd)
  have h₄ : ¬ 2 ∣ p := by omega
  have h₅ : ¬ 2 ∣ q := by omega
  have h₆ : 2 ∣ p+q := by omega
  have h₇ : 2 ∣ p-q := by omega
  have hp3 : p%3 = 1 ∨ p%3 = 2 := by omega
  have hq3 : q%3 = 0 ∨ q%3 = 1 ∨ q%3 = 2 := by omega
  simp only [exotic,mark,h₆,h₇,h₄,h₅,h₃,↓reduceIte]
  split_ifs <;> rcases hp3 with hp3|hp3 <;>
    rcases hq3 with hq3|hq3|hq3 <;> first | omega | norm_num

end PrimeLaw.OddPairs
