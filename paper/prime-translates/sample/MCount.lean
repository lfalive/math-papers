import MCells

open Finset Real PrimePairSieve PrimePairSieve.Critical
open scoped Classical
noncomputable section
namespace Pool

variable {S : Finset ℕ} {r : ℕ}

lemma factor_count (hs : Good S) (f : ℕ → ℕ → Prop) [∀ q, DecidablePred (f q)] :
    (((range (period S)).filter (fun n => ∀ q ∈ S, f q (n % q))).card:ℝ) =
      ∏ q ∈ S, (((range q).filter (f q)).card:ℝ) := by
  have ht := complete hs (fun q i => if f q i then 1 else 0)
  simp only [tens,prod_ite_zero,prod_const_one,sum_boole] at ht
  exact ht

lemma allowed_count (hr : r.Prime) (n : ℕ) :
    (((range r).filter (fun i => i = 0 ↔ r ∣ n)).card:ℝ) =
      if r ∣ n then 1 else (r:ℝ)-1 := by
  have h₀ : 0 ∈ range r := mem_range.mpr hr.pos
  by_cases h : r ∣ n
  · simp [h,filter_eq',h₀]
  · simp only [h,iff_false,ite_false]
    change (((range r).filter (fun i => i ≠ 0)).card:ℝ) = _
    rw [filter_ne',card_erase_of_mem h₀,card_range,Nat.cast_sub hr.pos,Nat.cast_one]

lemma avoid_count (hr : r.Prime) (n : ℕ) :
    (((range r).filter (fun i => (i = 0 ↔ r ∣ n) ∧ i ≠ 1)).card:ℝ) =
      if r ∣ n then 1 else (r:ℝ)-2 := by
  have h₀ : 0 ∈ range r := mem_range.mpr hr.pos
  have h₁ : 1 ∈ (range r).erase 0 :=
    mem_erase.mpr ⟨one_ne_zero,mem_range.mpr hr.one_lt⟩
  by_cases h : r ∣ n
  · rw [← filter_filter]
    simp [h,hr.pos,filter_singleton]
  · rw [← filter_filter]
    simp only [h,iff_false,ite_false]
    change ((((range r).filter (fun i => i ≠ 0)).filter (fun i => i ≠ 1)).card:ℝ) = _
    rw [filter_ne',filter_ne',card_erase_of_mem h₁,card_erase_of_mem h₀,card_range,
      Nat.cast_sub (by have := hr.two_le;omega),Nat.cast_sub hr.pos,Nat.cast_one]
    ring

lemma cell_size (hs : Good S) (n : ℕ) :
    ((cell S n).card:ℝ) = ∏ q ∈ S, if q ∣ n then (1:ℝ) else (q:ℝ)-1 := by
  have h := factor_count hs (fun q i => i = 0 ↔ q ∣ n)
  have he (a : ℕ) : (∀ q ∈ S, a % q = 0 ↔ q ∣ n) ↔ ∀ q ∈ S, q ∣ a ↔ q ∣ n :=
    forall_congr' fun q => forall_congr' fun _ => iff_congr Nat.dvd_iff_mod_eq_zero.symm Iff.rfl
  simp_rw [he] at h
  exact h.trans (prod_congr rfl fun q hq => allowed_count (hs q hq) n)

lemma comp_size (hs : Good S) (n : ℕ) :
    ((compatible (period S) (cell S n) 1).card:ℝ) =
      ∏ q ∈ S, if q ∣ n then (1:ℝ) else (q:ℝ)-2 := by
  rw [compatible_cell hs]
  have h := factor_count hs (fun q i => (i = 0 ↔ q ∣ n) ∧ i ≠ 1)
  have he (a : ℕ) : (∀ q ∈ S, (a % q = 0 ↔ q ∣ n) ∧ a % q ≠ 1) ↔
      ∀ q ∈ S, (q ∣ a ↔ q ∣ n) ∧ a % q ≠ 1 :=
    forall_congr' fun q => forall_congr' fun _ => and_congr
      (iff_congr Nat.dvd_iff_mod_eq_zero.symm Iff.rfl) Iff.rfl
  simp_rw [he] at h
  exact h.trans (prod_congr rfl fun q hq => avoid_count (hs q hq) n)

end Pool
