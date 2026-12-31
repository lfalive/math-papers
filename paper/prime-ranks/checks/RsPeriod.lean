import RsCRT

open Finset
namespace RankSieve

theorem offset {m : ℕ} (hm : 0<m) (a : ℕ) (F : ℕ → ℚ)
    (hp : ∀ y, F (y%m)=F y) :
    (∑ y ∈ range m, F (a+y))=∑ y ∈ range m, F y := by
  have hi : Set.InjOn (fun y => (a+y)%m) ↑(range m) := by
    intro x hx y hy e
    have he : a+x ≡ a+y [MOD m] := e
    exact (Nat.ModEq.add_left_cancel (Nat.ModEq.refl a) he).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  have hs : (range m).image (fun y => (a+y)%m) = range m :=
    eq_of_subset_of_card_le
      (by intro z hz;obtain ⟨y,_,rfl⟩ := mem_image.mp hz; exact mem_range.mpr (Nat.mod_lt _ hm))
      (card_image_of_injOn hi).ge
  calc
    _ = ∑ y ∈ range m, F ((a+y)%m) := sum_congr rfl (fun _ _ => (hp _).symm)
    _ = _ := by rw [←sum_image hi,hs]

theorem remainder {m : ℕ} (hm : 0<m) (F : ℕ → ℚ) (c : ℚ)
    (hc : 0≤c) (hp : ∀ y, F (y%m)=F y) (hb : ∀ y, F y ≤ 1)
    (hs : (∑ y ∈ range m, F y) = m*c) (Y a : ℕ) :
    (∑ y ∈ range Y, F (a+y)) ≤ Y*c+m := by
  induction Y using Nat.strong_induction_on generalizing a with
  | ind Y ih =>
    by_cases hh : Y<m
    · calc
        _ ≤ ∑ _ ∈ range Y, (1:ℚ) := sum_le_sum fun _ _ => hb _
        _ = Y := by simp
        _ ≤ (m:ℚ) := Nat.cast_le.mpr hh.le
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hc)
    have hm' := ih (Y-m) (by omega) (a+m)
    rw [←Nat.add_sub_of_le (le_of_not_gt hh),sum_range_add,offset hm a F hp,hs]
    simp only [←Nat.add_assoc,Nat.cast_add,add_mul]
    exact le_trans (add_le_add_right hm' _) (by ring_nf; exact le_rfl)

theorem bounded {S : Finset ℕ} {f : ℕ → ℕ → ℚ} (hf : ∀ p∈S, ∀ x, |f p x| ≤ 1)
    (y : ℕ) : |test f S y| ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp [test]
  | @insert p S h ih =>
    rw [test,prod_insert h,abs_mul]
    exact (mul_le_mul (hf p (mem_insert_self ..) _) (ih fun i hi => hf i (mem_insert_of_mem hi))
      (abs_nonneg _) zero_le_one).trans (by simp)

end RankSieve

#print axioms RankSieve.offset
#print axioms RankSieve.remainder
#print axioms RankSieve.bounded
