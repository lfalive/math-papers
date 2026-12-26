import Exchange389
import Model389
open Finset SimpleGraph
namespace WoW389
noncomputable section
variable {V : Type} [DecidableEq V]

def retain (d : ℕ) : ℝ := ((d:ℝ) - 2) / d

theorem keep_pair (C : Finset V) (hc : 2 ≤ C.card) (f : V → ℝ) :
    ∃ U ⊆ C, U.card = 2 ∧ (∑ x ∈ U, f x) ≤ (1 - retain C.card) * (∑ x ∈ C, f x) := by
  obtain ⟨x,hx,hmin⟩ := exists_min_image C f (card_pos.mp (by omega))
  have hn := card_erase_of_mem hx
  obtain ⟨y,hy,hmin'⟩ := exists_min_image (C.erase x) f (card_pos.mp (by omega))
  have hxy := (mem_erase.mp hy).1
  refine ⟨{y,x},insert_subset (mem_erase.mp hy).2 (singleton_subset_iff.mpr hx),card_pair hxy,?_⟩
  rw [sum_insert (by simpa using hxy : y ∉ ({x} : Finset V)),sum_singleton]
  have hh := sum_le_sum (s := C.erase x) hmin'
  rw [sum_const,nsmul_eq_mul] at hh
  have he := add_sum_erase C f hx
  have hle := hmin y (mem_erase.mp hy).2
  have hr : (C.card : ℝ) = ((C.erase x).card:ℝ) + 1 := by
    exact_mod_cast (show C.card = (C.erase x).card + 1 by omega)
  have hk : (1:ℝ) ≤ (C.erase x).card := by exact_mod_cast (show 1 ≤ (C.erase x).card by omega)
  have hpos : (0:ℝ) < C.card := by linarith
  have e : 1 - retain C.card = 2 / (C.card:ℝ) := by
    unfold retain
    field_simp
    ring
  rw [e,div_mul_eq_mul_div,le_div_iff₀ hpos,hr]
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hle)]

theorem keep_many (A B : Finset V) (M : V → Finset V)
    (hm : ∀ v ∈ B, M v ⊆ A) (hc : ∀ v ∈ B, 2 ≤ (M v).card)
    (f : V → ℝ) :
    ∃ J ⊆ A, (∀ v ∈ B, 2 ≤ (M v \ J).card) ∧
      (∑ x ∈ A, f x * ∏ v ∈ B, if x ∈ M v then retain (M v).card else 1) ≤
       ∑ x ∈ J, f x := by
  induction B using Finset.induction_on generalizing f with
  | empty => exact ⟨A,Subset.rfl,by simp,by simp⟩
  | @insert b B hb ih =>
    let g := fun x => f x * ∏ v ∈ B, if x ∈ M v then retain (M v).card else 1
    have hs := hm b (mem_insert_self _ _)
    obtain ⟨U,hu,he,hk⟩ := keep_pair (M b) (hc b (mem_insert_self _ _)) g
    obtain ⟨J,hj,hk',hl⟩ := ih (fun v hv => hm v (mem_insert_of_mem hv))
      (fun v hv => hc v (mem_insert_of_mem hv)) (fun x => if x ∈ U then 0 else f x)
    refine ⟨J \ U,sdiff_subset.trans hj,?_,?_⟩
    · intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · rw [← he]
        exact card_le_card (fun x hx => mem_sdiff.mpr ⟨hu hx,fun h => (mem_sdiff.mp h).2 hx⟩)
      · exact (hk' v hv).trans (card_le_card (sdiff_subset_sdiff Subset.rfl sdiff_subset))
    · have elim : ∀ (S : Finset V) (w : V → ℝ),
          ∑ x ∈ S, (if x ∈ U then 0 else w x) = ∑ x ∈ S \ U, w x := by
        intro S w
        rw [show S \ U = S.filter (fun x => x ∉ U) by ext; simp, sum_filter]
        simp
      rw [elim J f] at hl
      apply le_trans _ hl
      have rhs : ∑ x ∈ A, (if x ∈ U then 0 else f x) *
          (∏ v ∈ B, if x ∈ M v then retain (M v).card else 1) =
          (∑ x ∈ A, g x) - ∑ x ∈ U, g x := by
        simp only [ite_mul,zero_mul]
        change (∑ x ∈ A, if x ∈ U then 0 else g x) = _
        rw [elim A g,sum_sdiff_eq_sub (hu.trans hs)]
      have lhs : (∑ x ∈ A, f x * ∏ v ∈ insert b B,
          if x ∈ M v then retain (M v).card else 1) =
          (∑ x ∈ A, g x) - (1 - retain (M b).card) * ∑ x ∈ M b, g x := by
        have hid : A.filter (fun x => x ∈ M b) = M b := by
          ext x
          exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hs h,h⟩⟩
        conv_rhs => rhs; rhs; rw [← hid,sum_filter]
        rw [mul_sum,← sum_sub_distrib]
        refine sum_congr rfl fun x _ => ?_
        rw [prod_insert hb]
        unfold g
        split <;> ring
      rw [rhs,lhs]
      exact sub_le_sub_left hk _
end
end WoW389
