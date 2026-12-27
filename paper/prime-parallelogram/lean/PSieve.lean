import PPair

/-! An upper bound for primes in any progression; no reduction condition on its residue. -/
noncomputable section
namespace PrimeLaw.Sift
open Finset

def coeff (d : ℕ) : ℝ := mu d / d

def pool (x m c : ℕ) := (strip x m c).filter Nat.Prime

lemma mem_pool {x m c i : ℕ} :
    i ∈ pool x m c ↔ (i ≤ x ∧ i ≡ c [MOD m]) ∧ i.Prime := by
  simp [pool,mem_strip]

def Covers (m k : ℕ) := ∀ d : ℕ, d.Coprime k → d.Coprime m

lemma weighted_error {x m z k d e : ℕ} (hm : 0 < m) (hk : Covers m k)
    (h₁ : d ∈ sqbox z k) (h₂ : e ∈ sqbox z k) (c : ℕ) :
    |(∑ n ∈ strip x m c, (coeff d * wave d n) * (coeff e * wave e n)) -
     (if d=e then (x:ℝ)/m * e.totient / (e:ℝ)^2 else 0)| ≤ (z:ℝ)^2 := by
  obtain ⟨⟨⟨hd, hdz⟩,hc⟩,_⟩ := mem_sqbox.mp h₁
  obtain ⟨⟨⟨he, hez⟩,hf⟩,hs⟩ := mem_sqbox.mp h₂
  have w := wave_pair (x:=x) hm hd he (hk d hc) (hk e hf) c
  have hid : (if d=e then (x:ℝ)/m * e.totient / (e:ℝ)^2 else 0) =
      coeff d * coeff e * ((x:ℝ)/m * (if d=e then (e.totient:ℝ) else 0)) := by
    split
    · subst d
      rw [← sq, coeff, div_pow, sq_mu hs]
      ring
    · ring
  simp_rw [hid, mul_mul_mul_comm (coeff d) _ (coeff e), ← mul_sum]
  rw [← mul_sub,abs_mul]
  have hab : |coeff d * coeff e| ≤ 1/((d:ℝ)*e) := by
    rw [coeff, coeff, div_mul_div_comm, abs_div, abs_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ d*e)]
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) (abs_mu _)).trans
      (abs_mu _)) (by positivity)
  calc
    _ ≤ 1/((d:ℝ)*e) * (d * (e*(d*e))) :=
      mul_le_mul hab w (abs_nonneg _) (by positivity)
    _ = (d:ℝ) * e := by
      have : (0:ℝ) < d := by exact_mod_cast hd
      have : (0:ℝ) < e := by exact_mod_cast he
      field_simp
    _ ≤ _ := by rw [sq]; gcongr

theorem mean_square {m k : ℕ} (hm : 0 < m) (hk : Covers m k) (x z c : ℕ) :
    ∑ n ∈ strip x m c, (ampl z k n)^2 ≤ (x:ℝ)/m * mass z k + (z:ℝ)^4 := by
  let w := fun d n => coeff d * wave d n
  let main := fun d e : ℕ => if d=e then (x:ℝ)/m * e.totient / (e:ℝ)^2 else 0
  have h₀ := double_abs (sqbox z k) (sqbox z k)
    (fun d e => ∑ n ∈ strip x m c, w d n * w e n) main ((z:ℝ)^2)
    (fun _ h _ h' => weighted_error hm hk h h' c)
  have hdiag : (∑ d ∈ sqbox z k, ∑ e ∈ sqbox z k, main d e) ≤ (x:ℝ)/m * mass z k := by
    rw [mass, mul_sum]
    apply sum_le_sum
    intro d hd
    have hp : 0 < d := (mem_sqbox.mp hd).1.1.1
    simp only [main, sum_ite_eq, ite_eq_left hd]
    calc
      _ ≤ (x:ℝ)/m * d / (d:ℝ)^2 := by gcongr; exact Nat.totient_le _
      _ = _ := by field_simp
  have herr : ((sqbox z k).card:ℝ) * ((sqbox z k).card * (z:ℝ)^2) ≤ (z:ℝ)^4 := by
    calc
      _ ≤ (z:ℝ) * (z * (z:ℝ)^2) := by gcongr <;> exact mass_card _ _
      _ = _ := by ring
  simp only [sq]
  change (∑ n ∈ strip x m c, (∑ d ∈ sqbox z k, w d n)*(∑ d ∈ sqbox z k, w d n)) ≤ _
  rw [regroup]
  linarith only [hdiag,herr,(abs_le.mp h₀).2]

lemma large_pool {m k z : ℕ} (hm : 0 < m) (hk : Covers m k) (hz : 1 ≤ z) (x c : ℕ) :
    ((pool x m c).card:ℝ) ≤ (x:ℝ)/m / mass z k + (z:ℝ)^4 + z := by
  let s := pool x m c
  let l := s.filter (fun n => z < n)
  have hi : l ⊆ strip x m c := fun _ hn => (mem_filter.mp (mem_filter.mp hn).1).1
  have hm₁ := mass_one hz k
  have hm₀ : 0 < mass z k := by linarith
  have hsl : (s.card:ℝ) ≤ l.card + (z:ℝ) := by
    have hsub : s ⊆ l ∪ Icc 1 z := by
      intro i hi'
      by_cases h : z < i
      · exact mem_union_left _ (mem_filter.mpr ⟨hi',h⟩)
      · exact mem_union_right _ (mem_Icc.mpr ⟨(mem_pool.mp hi').2.pos,by omega⟩)
    have h := (card_le_card hsub).trans (card_union_le _ _)
    rw [Nat.card_Icc] at h
    exact_mod_cast (show s.card ≤ l.card + z by omega)
  refine hsl.trans (add_le_add_left ?_ _)
  have h₁ : (l.card:ℝ) * mass z k ^2 ≤ (x:ℝ)/m * mass z k + (z:ℝ)^4 := by
    refine le_trans ?_ (mean_square hm hk x z c)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => sq_nonneg _))
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun n hn => le_of_eq ?_
    obtain ⟨hp,hl⟩ := mem_filter.mp hn
    rw [ampl_prime (mem_pool.mp hp).2 hl]
  apply le_of_mul_le_mul_right _ (pow_pos hm₀ 2)
  rw [add_mul, show (x:ℝ)/m/mass z k * mass z k ^2 = (x:ℝ)/m*mass z k by field_simp]
  exact h₁.trans (add_le_add le_rfl
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hm₁)))

theorem estimate {x m k z : ℕ} {B C : ℝ}
    (hm : 0 < m) (hk : Covers m k) (hz : 1 ≤ z)
    (hu : x < (z+1)^8) (hlog : 0 < Real.log x)
    (hb : Real.log ((z:ℝ)+1) ≤ B * mass z k)
    (hC : C = 8 * B) (c : ℕ) :
    ((pool x m c).card:ℝ) ≤ C * (x:ℝ)/m / Real.log x + (z:ℝ)^4 + z := by
  refine (large_pool hm hk hz x c).trans (add_le_add_left (add_le_add_left ?_ _) _)
  have hx : 0 < x := by
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at hlog
  have h₁ := Real.log_le_log (by positivity) (show (x:ℝ) ≤ ((z:ℝ)+1)^8 by exact_mod_cast hu.le)
  rw [Real.log_pow] at h₁
  have h₂ : Real.log x ≤ C * mass z k := by
    rw [hC]
    norm_num at h₁
    linarith
  have hp : 0 < mass z k := lt_of_lt_of_le one_pos (mass_one hz k)
  rw [div_le_div_iff₀ hp hlog]
  calc
    _ ≤ (x:ℝ)/m * (C * mass z k) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by ring

end PrimeLaw.Sift
