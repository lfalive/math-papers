import LayerWalk

namespace VisitWalk
open Finset

/-- Finite constraints for a family covering some complete walk through its
nth return. A member at level m represents the departure of index m-rank x. -/
structure Cover (n : ℕ) (C : ℕ → Finset ℤ) : Prop where
  small : ∀ m, C m ⊆ box m
  root : 0 ∈ C n
  step : ∀ m x, x ∈ C m → shift m x ∈ C m
  lower : ∀ m x, x ∈ C (m+1) → x ∈ box m → x ∈ C m

theorem cover_fired {n t : ℕ} (hn : 0 < n) (ht : time n = some t) :
    Cover n (fired t) := by
  obtain ⟨h,hv⟩ := index_time.mp ht
  refine ⟨fun m => filter_subset _ _,?_,fun m _ => forward h,fun m _ => down⟩
  simpa [height,hv]

variable {n t : ℕ} {C : ℕ → Finset ℤ}

theorem Cover.weaken (hc : Cover n C) {m k : ℕ} {x : ℤ}
    (h : m ≤ k) (hx : x ∈ C k) (hr : rank x < m) : x ∈ C m := by
  induction h with
  | refl => exact hx
  | @step k hk ih =>
    exact ih (hc.lower k x hx (mem_box.mpr (hr.trans_le hk)))

/-- The walk uses the least of all admissible covers. -/
theorem Cover.includes (hc : Cover n C) (ht : time n = some t) (m : ℕ) :
    fired t m ⊆ C m := by
  intro x hx
  obtain ⟨i,hi,rfl,rfl⟩ := fired_source.mp hx
  clear hx
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h0 : pos i = 0
    · exact hc.weaken (level_bound (index_time.mp ht).2.le i hi)
        (h0.symm ▸ hc.root : pos i ∈ C n) (by unfold level height; omega)
    have hcnt := count_arrivals i (pos i)
    rw [ite_eq_right h0,ite_eq_left rfl] at hcnt
    have hex : ∃ k ∈ arrivals i (pos i), level i ≤ k := by
      by_contra! he
      have sl : arrivals i (pos i) ⊆ Ioc (rank (pos i)) (height i (pos i)) := by
        intro k hk
        have hlt := he k hk
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
        refine mem_Ioc.mpr ⟨(mem_filter.mp hj).2 ▸ target_rank j,?_⟩
        exact Nat.le_of_lt_succ hlt
      have le := card_le_card sl
      rw [Nat.card_Ioc,height] at le
      omega
    obtain ⟨k,hk,hki⟩ := hex
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    obtain ⟨hj,hp⟩ := mem_filter.mp hj
    have hji := mem_range.mp hj
    have hh := hc.step _ _ (ih j hji (hji.trans hi))
    rw [shift_pos,hp] at hh
    exact hc.weaken hki hh (by unfold level height; omega)

def mass (n : ℕ) (C : ℕ → Finset ℤ) := ∑ m ∈ range (n+1), (C m).card

theorem Cover.time_le (hc : Cover n C) (ht : time n = some t) : t ≤ mass n C :=
  (time_eq (index_time.mp ht).2.le).trans_le
    (sum_le_sum (fun m _ => card_le_card (hc.includes ht m)))

theorem time_min (hn : 0 < n) (ht : time n = some t) :
    IsLeast {u | ∃ C : ℕ → Finset ℤ, Cover n C ∧ mass n C = u} t :=
  ⟨⟨fired t,cover_fired hn ht,(time_eq (index_time.mp ht).2.le).symm⟩,by
    rintro u ⟨C,hc,rfl⟩
    exact hc.time_le ht⟩

theorem reduce_lower (hn : 0 < n) :
    (∃ t, time n = some t ∧ n^2 ≤ t + 5*n) ↔
    ∀ C : ℕ → Finset ℤ, Cover n C → n^2 ≤ mass n C + 5*n := by
  constructor
  · rintro ⟨t,ht,h⟩ C hc
    have he := hc.time_le ht
    omega
  · intro h
    obtain ⟨t,ht⟩ := time_exists n
    obtain ⟨C,hc,he⟩ := (time_min hn ht).1
    exact ⟨t,ht,he ▸ h C hc⟩

#print axioms Cover.includes
#print axioms time_min
#print axioms reduce_lower

end VisitWalk
