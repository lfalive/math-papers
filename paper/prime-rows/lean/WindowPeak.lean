import RowBias
open Finset Polynomial
namespace PrimeRows.Amplifier
noncomputable section

def energy (B : Finset ℂ) (f : ℂ → ℂ) := ∑ z ∈ B, ‖f z‖^2

variable (Q : Finset ℕ) (w : ℕ → ℝ)
theorem rotation {Y : ℕ} (hy : 0 < Y) (r : ℕ) :
    (∑ z ∈ nthRootsFinset Y (1:ℂ), signal Q w z * z^r) =
    ((∑ q ∈ Q, if Y ∣ q+r then w q*Y else 0 : ℝ):ℂ) := by
  unfold signal
  simp only [sum_mul,mul_assoc,← pow_add]
  rw [sum_comm,Complex.ofReal_sum]
  apply sum_congr rfl
  intro q _
  rw [← mul_sum,roots_sum hy]
  split <;> simp

theorem peak {p Y : ℕ} (hy : 0 < Y) (hw : ∀ q ∈ Q, 0 ≤ w q) (hp : p ∈ Q) :
    Y * (w p)^2 ≤ energy (nthRootsFinset Y (1:ℂ)) (signal Q w) := by
  let r := Y-p%Y
  have hd : Y ∣ p+r := by
    have ha := Nat.mod_add_div p Y
    have hb := Nat.mod_lt p hy
    refine ⟨p/Y+1,?_⟩
    rw [Nat.mul_add,Nat.mul_one]
    unfold r
    omega
  let B := nthRootsFinset Y (1:ℂ)
  have hB : B.card = Y := (Complex.isPrimitiveRoot_exp Y hy.ne').card_nthRootsFinset
  have hh : w p*Y ≤ ∑ z ∈ B, ‖signal Q w z‖ := by
    calc
      _ ≤ ∑ q ∈ Q, if Y ∣ q+r then w q*Y else 0 := by
        have hi := single_le_sum (f:=fun q => if Y ∣ q+r then w q*Y else 0)
          (fun q hq => by split;exact mul_nonneg (hw q hq) (by positivity);exact le_rfl) hp
        rwa [ite_eq_left hd] at hi
      _ ≤ ‖∑ z ∈ B, signal Q w z * z^r‖ := by
        unfold B
        rw [rotation Q w hy,Complex.norm_real,Real.norm_eq_abs]
        exact le_abs_self _
      _ ≤ _ := by
        apply le_trans (norm_sum_le ..)
        apply sum_le_sum
        intro z hz
        have he := (mem_nthRootsFinset hy (1:ℂ)).mp hz
        have hn : ‖z‖ = 1 := by
          apply pow_left_inj₀ (norm_nonneg z) zero_le_one hy.ne' |>.mp
          rw [← norm_pow,he,norm_one,one_pow]
        rw [norm_mul,norm_pow,hn,one_pow,mul_one]
  have ha := sq_sum_le_card_mul_sum_sq (s:=B) (f:=fun z => ‖signal Q w z‖)
  rw [hB] at ha
  have hl := (pow_le_pow_left₀ (mul_nonneg (hw p hp) (Nat.cast_nonneg _)) hh 2).trans ha
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hy : (0:ℝ) < Y)
  unfold energy
  simpa only [mul_pow,sq,mul_assoc,mul_left_comm,mul_comm] using hl

#print axioms rotation
#print axioms peak
end
end PrimeRows.Amplifier
