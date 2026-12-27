import PSums
import Mathlib.Data.Nat.Totient

/-! Two exact Möbius inversions for the mean square of a divisor sum. -/
noncomputable section
namespace PrimeLaw.Sift

open Finset
open scoped ArithmeticFunction.Moebius

def mu (d : ℕ) : ℝ := (μ d : ℝ)

lemma abs_mu (d : ℕ) : |mu d| ≤ 1 := by
  unfold mu
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))

lemma sq_mu {d : ℕ} (hd : Squarefree d) : mu d ^ 2 = 1 := by
  unfold mu
  exact_mod_cast (ArithmeticFunction.moebius_sq.trans (ite_eq_left hd))

lemma invert {f g : ℕ → ℝ} (h : ∀ n > 0, ∑ i ∈ n.divisors, f i = g n)
    {d : ℕ} (hd : 0 < d) :
    ∑ a ∈ d.divisors, mu (d/a) * g a = f d := by
  have he := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp h d hd
  rw [Nat.sum_divisorsAntidiagonal' (fun i j => (μ i : ℝ) * g j)] at he
  exact he

lemma inner {e : ℕ} (he : 0 < e) (a : ℕ) :
    ∑ b ∈ e.divisors, mu (e/b) * (a.gcd b : ℝ) =
      if e ∣ a then (e.totient : ℝ) else 0 := by
  apply invert (g:=fun b => (a.gcd b:ℝ))
    (f:=fun i => if i ∣ a then (i.totient:ℝ) else 0) _ he
  intro n hn
  have h : n.divisors.filter (fun b => b ∣ a) = (a.gcd n).divisors := by
    have hg : 0 < a.gcd n := Nat.gcd_pos_of_pos_right a hn
    ext b
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    simp [hg.ne', hn.ne', and_comm]
  rw [← sum_filter,h, ← Nat.cast_sum, Nat.sum_totient]

lemma orthogonal {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    ∑ a ∈ d.divisors, ∑ b ∈ e.divisors,
      mu (d/a) * mu (e/b) * (a.gcd b : ℝ) =
    if d = e then (e.totient:ℝ) else 0 := by
  simp_rw [mul_assoc, ← mul_sum, inner he]
  apply invert (g:=fun i => if e ∣ i then (e.totient:ℝ) else 0)
    (f:=fun i => if i = e then (e.totient:ℝ) else 0) _ hd
  intro n hn
  simp [Nat.mem_divisors, hn.ne']

def wave (d n : ℕ) : ℝ :=
  ∑ a ∈ d.divisors, mu (d/a) * a * (if a ∣ n then 1 else 0)

lemma wave_prime {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (h : d < p) :
    wave d p = mu d := by
  unfold wave
  rw [sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr hd.ne')]
  · simp
  intro a ha hne
  have ha' := Nat.le_of_dvd hd (Nat.mem_divisors.mp ha).1
  have hnd : ¬ a ∣ p := fun h' => by have := (hp.dvd_iff_eq hne).mp h'; omega
  simp [hnd]

def ampl (z k n : ℕ) : ℝ :=
  ∑ d ∈ sqbox z k, mu d / d * wave d n

theorem ampl_prime {z p : ℕ} (hp : p.Prime) (h : z < p) (k : ℕ) :
    ampl z k p = mass z k := by
  apply sum_congr rfl
  intro d hd
  obtain ⟨⟨⟨h₁,h₂⟩,_⟩,hs⟩ := mem_sqbox.mp hd
  rw [wave_prime h₁ hp (h₂.trans_lt h), div_mul_eq_mul_div, ← sq, sq_mu hs, one_div]

end PrimeLaw.Sift
