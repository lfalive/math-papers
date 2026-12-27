import PResidue
import POrthogonal

noncomputable section
namespace PrimeLaw.Sift
open Finset

lemma regroup {ι κ ν : Type} (s : Finset ι) (t : Finset κ) (u : Finset ν)
    (f : ι → ν → ℝ) (g : κ → ν → ℝ) :
    ∑ n ∈ u, (∑ i ∈ s, f i n)*(∑ j ∈ t, g j n) =
      ∑ i ∈ s, ∑ j ∈ t, ∑ n ∈ u, f i n * g j n := by
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

lemma pair_error {x m a b : ℕ} (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime m) (hd : b.Coprime m) (c : ℕ) :
    |((∑ n ∈ strip x m c, ((a:ℝ) * (if a ∣ n then 1 else 0)) *
        ((b:ℝ) * (if b ∣ n then 1 else 0))) - (x:ℝ)/m * (a.gcd b:ℝ))| ≤
      (a:ℝ) * b := by
  have hl : m.Coprime (a.lcm b) :=
    (hc.symm.mul_right hd.symm).of_dvd_right (Nat.lcm_dvd_mul _ _)
  obtain ⟨r,hr⟩ := strip_mul hl x c 0
  have hfilter : (strip x m c).filter (fun n => a ∣ n ∧ b ∣ n) =
      strip x (m*a.lcm b) r := by
    rw [← hr]
    ext i
    simp only [mem_filter,mem_strip,mem_inter,Nat.modEq_zero_iff_dvd,Nat.lcm_dvd_iff]
    tauto
  have hsum :
      (∑ n ∈ strip x m c, ((a:ℝ) * (if a ∣ n then 1 else 0)) *
        ((b:ℝ) * (if b ∣ n then 1 else 0))) =
      (a:ℝ)*b * ((strip x (m*a.lcm b) r).card:ℝ) := by
    rw [← hfilter, Finset.card_filter, Nat.cast_sum, mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases u : a ∣ i <;> by_cases v : b ∣ i <;> simp [u,v]
  have hpos := Nat.lcm_pos ha hb
  have heq : (a:ℝ)*b * (x / ((m*a.lcm b:ℕ):ℝ)) = (x:ℝ)/m * (a.gcd b:ℝ) := by
    rw [Nat.cast_mul, ← Nat.cast_mul, ← Nat.gcd_mul_lcm, Nat.cast_mul]
    field_simp
  rw [hsum, ← heq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ a*b)]
  exact mul_le_of_le_one_right (by positivity) (strip_error (Nat.mul_pos hm hpos) _ _)

lemma double_abs {ι κ : Type} (s : Finset ι) (t : Finset κ) (f g : ι → κ → ℝ) (B : ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ t, |f i j - g i j| ≤ B) :
    |(∑ i ∈ s, ∑ j ∈ t, f i j) - ∑ i ∈ s, ∑ j ∈ t, g i j| ≤
       (s.card:ℝ)*((t.card:ℝ)*B) := by
  simp_rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum (h i hi)

lemma wave_pair {x m d e : ℕ} (hm : 0 < m) (hd : 0 < d) (he : 0 < e)
    (dc : d.Coprime m) (ec : e.Coprime m) (c : ℕ) :
    |(∑ n ∈ strip x m c, wave d n * wave e n) -
        (x:ℝ)/m * (if d=e then (e.totient:ℝ) else 0)| ≤ (d:ℝ) * (e*(d*e)) := by
  unfold wave
  rw [regroup _ _ _ (fun a n => mu (d/a) * a * (if a ∣ n then 1 else 0))
    (fun b n => mu (e/b) * b * (if b ∣ n then 1 else 0)), ← orthogonal hd he]
  simp_rw [mul_sum]
  refine le_trans (double_abs _ _ _ _ ((d:ℝ)*e) ?_) ?_
  case refine_2 => gcongr <;> apply Nat.card_divisors_le_self
  intro a hae b hbe
  have da := (Nat.mem_divisors.mp hae).1
  have db := (Nat.mem_divisors.mp hbe).1
  have ha := Nat.pos_of_dvd_of_pos da hd
  have hb := Nat.pos_of_dvd_of_pos db he
  have h₀ := pair_error (x:=x) hm ha hb (dc.of_dvd_left da) (ec.of_dvd_left db) c
  have trim (n : ℕ) : mu (d/a) * a * (if a ∣ n then 1 else 0) *
      (mu (e/b) * b * (if b ∣ n then 1 else 0)) =
      mu (d/a) * mu (e/b) * ((a * (if a ∣ n then 1 else 0)) *
        (b * (if b ∣ n then 1 else 0)):ℝ) := by ring
  simp_rw [trim, ← mul_sum]
  rw [mul_left_comm ((x:ℝ)/m), ← mul_sub, abs_mul, abs_mul]
  have ht : |mu (d/a)| * |mu (e/b)| ≤ 1 :=
    (mul_le_of_le_one_left (abs_nonneg _) (abs_mu _)).trans (abs_mu _)
  refine (mul_le_of_le_one_left (abs_nonneg _) ht).trans (h₀.trans ?_)
  gcongr
  · exact Nat.le_of_dvd hd da
  · exact Nat.le_of_dvd he db

end PrimeLaw.Sift
