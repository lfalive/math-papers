import BinaryVisit

namespace VisitWalk
open Finset

/-- Nested unvisited sets. Above the top layer the whole box may be used here. -/
structure Gaps (n : ℕ) (A : ℕ → Finset ℤ) : Prop where
  small : ∀ m, A m ⊆ box m
  root : 0 ∉ A n
  step : ∀ m x, x ∈ A m → shift m x ∈ A m
  grows : ∀ m, A m ⊆ A (m+1)

def other (A : ℕ → Finset ℤ) (m : ℕ) := box m \ A m

variable {n t : ℕ} {A : ℕ → Finset ℤ}

theorem other_step (h : ∀ m x, x ∈ A m → shift m x ∈ A m) :
    ∀ m x, x ∈ other A m → shift m x ∈ other A m := by
  intro m x hx
  obtain ⟨hb,ha⟩ := mem_sdiff.mp hx
  apply mem_sdiff.mpr
  refine ⟨mem_box.mpr (shift_rank (mem_box.mp hb)),?_⟩
  intro hs
  have he : (A m).image (shift m) = A m := by
    apply eq_of_subset_of_card_le
    · rintro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact h m z hz
    · rw [card_image_of_injOn (shift_injective m).injOn]
  rw [← he] at hs
  obtain ⟨z,hz,he'⟩ := mem_image.mp hs
  exact ha (shift_injective m he' ▸ hz)

theorem Cover.gaps (hc : Cover n A) : Gaps n (other A) := by
  refine ⟨fun m => sdiff_subset, fun h => (mem_sdiff.mp h).2 hc.root,other_step hc.step,?_⟩
  intro m x hx
  obtain ⟨hb,ha⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨mem_box.mpr (Nat.lt_succ_of_lt (mem_box.mp hb)),
    fun h => ha (hc.lower m x h hb)⟩

theorem Gaps.cover (ha : Gaps n A) (hn : 0 < n) : Cover n (other A) := by
  refine ⟨fun m => sdiff_subset,mem_sdiff.mpr ⟨by simpa,ha.root⟩,other_step ha.step,?_⟩
  intro m x hx hb
  exact mem_sdiff.mpr ⟨hb,fun h => (mem_sdiff.mp hx).2 (ha.grows m h)⟩

theorem mass_split (hs : ∀ m, A m ⊆ box m) : mass n A + mass n (other A) = n*(n+1) := by
  rw [mass,mass,← sum_add_distrib,← box_sum]
  apply sum_congr rfl
  intro m hm
  rw [other,card_sdiff_of_subset (hs m)]
  have := card_le_card (hs m); omega

theorem gap_max (hn : 0 < n) (ht : time n = some t) :
    IsGreatest {v | ∃ A : ℕ → Finset ℤ, Gaps n A ∧ mass n A = v} (n*(n+1)-t) := by
  have hc := cover_fired hn ht
  constructor
  · refine ⟨_,hc.gaps,?_⟩
    have he := mass_split (n:=n) hc.small
    have h : t = mass n (fired t) := time_eq (index_time.mp ht).2.le
    omega
  · rintro u ⟨B,hb,rfl⟩
    have h := (hb.cover hn).time_le ht
    have hh := mass_split (n:=n) hb.small
    omega

theorem exact_gap (hn : 0 < n) :
    (∃ t, time n = some t ∧ n^2 ≤ t + 5*n) ↔
    ∀ A : ℕ → Finset ℤ, Gaps n A → mass n A ≤ 6*n := by
  have hn' : n*(n+1) = n^2 + n := by ring
  constructor
  · rintro ⟨t,ht,h⟩ B hb
    have h' := (gap_max hn ht).2 (show mass n B ∈
        {v | ∃ A : ℕ → Finset ℤ, Gaps n A ∧ mass n A = v} from ⟨B,hb,rfl⟩)
    omega
  · intro h
    obtain ⟨t,ht⟩ := time_exists n
    obtain ⟨B,hb,he⟩ := (gap_max hn ht).1
    have := h B hb
    exact ⟨t,ht,by omega⟩

theorem Gaps.bound (ha : Gaps n A) (hn : 0 < n) : mass n A ≤ cost (2*n) := by
  have h := (ha.cover hn).upper_loss
  have hh := mass_split (n:=n) ha.small
  omega

#print axioms gap_max
#print axioms exact_gap
#print axioms Gaps.bound

end VisitWalk
