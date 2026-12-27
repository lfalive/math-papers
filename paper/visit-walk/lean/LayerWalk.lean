/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
Modified 27 December 2026 by lfalive. The iteration and indexing were
rewritten as named definitions, with independent proofs of their properties.
-/

import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The visit-count walk of Alper Ferudun, OEIS A399658.
The iteration and indexing convention follow the Formal Conjectures project,
FormalConjectures/OEIS/399658.lean (Apache License 2.0).
-/

namespace VisitWalk
open Finset

/-- The visit count of the current site is taken before departure. -/
def state : ℕ → ℤ × List ℤ := Nat.rec (0,[]) (fun _ s =>
  let x := s.1
  let j : ℤ := (s.2.count x : ℤ) + 1
  (if 0 < x then x - j else x + j, x :: s.2))

def pos (t : ℕ) : ℤ := (state t).1

def visits (t : ℕ) (x : ℤ) : ℕ := (state t).2.count x

def rank (x : ℤ) : ℕ := if 0 < x then (x - 1).toNat else (-x).toNat

def height (t : ℕ) (x : ℤ) : ℕ := rank x + visits t x

def level (t : ℕ) := height t (pos t) + 1

def box (m : ℕ) := Icc (1 - (m : ℤ)) (m : ℤ)

/-- After translating the coordinates by m this is doubling modulo 2m+1. -/
def shift (m : ℕ) (x : ℤ) : ℤ :=
  if 0 < x then 2*x - (m:ℤ) - 1 else 2*x + (m:ℤ)

def fired (t m : ℕ) := (box m).filter (fun x => m ≤ height t x)

def arrivals (t : ℕ) (x : ℤ) := ((range t).filter (fun i => pos (i+1) = x)).image level

@[simp] theorem pos_zero : pos 0 = 0 := rfl

@[simp] theorem visits_zero (x : ℤ) : visits 0 x = 0 := rfl

@[simp] theorem rank_zero : rank 0 = 0 := rfl

theorem pos_succ (t : ℕ) : pos (t+1) =
    if 0 < pos t then pos t - ((visits t (pos t) : ℤ) + 1)
    else pos t + ((visits t (pos t) : ℤ) + 1) := rfl

theorem visits_succ (t : ℕ) (x : ℤ) :
    visits (t+1) x = visits t x + if pos t = x then 1 else 0 := by
  change (pos t :: (state t).2).count x = _
  simp only [List.count_cons,beq_iff_eq,visits]

theorem visits_mono {s t : ℕ} (h : s ≤ t) (x : ℤ) : visits s x ≤ visits t x := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [visits_succ]; omega

theorem height_mono {s t : ℕ} (h : s ≤ t) (x : ℤ) : height s x ≤ height t x :=
  Nat.add_le_add_left (visits_mono h x) _

theorem next_level {s t : ℕ} (h : s < t) : level s ≤ height t (pos s) := by
  have hg := visits_mono h (pos s)
  rw [visits_succ,ite_eq_left rfl] at hg
  unfold level height
  omega

@[simp] theorem mem_box {m : ℕ} {x : ℤ} : x ∈ box m ↔ rank x < m := by
  rw [box,mem_Icc,rank]
  split <;> omega

@[simp] theorem size_box (m : ℕ) : (box m).card = 2*m := by
  rw [box,Int.card_Icc]; omega

@[simp] theorem mem_fired {t m : ℕ} {x : ℤ} :
    x ∈ fired t m ↔ rank x < m ∧ m ≤ height t x := by
  rw [fired,mem_filter,mem_box]

theorem fired_source {t m : ℕ} {x : ℤ} :
    x ∈ fired t m ↔ ∃ i < t, level i = m ∧ pos i = x := by
  induction t with
  | zero => simp [height]
  | succ t ih =>
    rw [mem_fired, height, visits_succ, ← Nat.add_assoc]
    rw [mem_fired] at ih
    change rank x < m ∧ height t x + (if pos t = x then 1 else 0) ≥ m ↔ _
    rw [show (∃ i < t+1, level i = m ∧ pos i = x) ↔
        (∃ i < t, level i = m ∧ pos i = x) ∨ (level t = m ∧ pos t = x) by
          constructor
          · rintro ⟨i,hi,he⟩
            by_cases e : i = t
            · exact Or.inr (e ▸ he)
            · exact Or.inl ⟨i,by omega,he⟩
          · rintro (⟨i,hi,he⟩ | he)
            · exact ⟨i,by omega,he⟩
            · exact ⟨t,by omega,he⟩, ← ih]
    by_cases e : pos t = x
    · rw [ite_eq_left e,level,e]
      unfold height; omega
    · rw [ite_eq_right e]
      simp [e]

theorem shift_pos (t : ℕ) : shift (level t) (pos t) = pos (t+1) := by
  rw [shift,level,height,rank,pos_succ]
  split <;> omega

theorem shift_injective (m : ℕ) : Function.Injective (shift m) := by
  intro x y h
  unfold shift at h
  split_ifs at h <;> omega

theorem shift_rank {m : ℕ} {x : ℤ} (h : rank x < m) : rank (shift m x) < m := by
  rw [← mem_box,box,mem_Icc,shift]
  rw [rank] at h
  split_ifs at * <;> omega

theorem target_rank (t : ℕ) : rank (pos (t+1)) < level t := by
  rw [← shift_pos]; apply shift_rank; unfold level height; omega

theorem unique_time {i j : ℕ} (hp : pos i = pos j) (hl : level i = level j) : i = j := by
  rcases lt_trichotomy i j with hij | h | hji
  · have hh := next_level hij
    rw [hp] at hh
    unfold level at hl hh
    omega
  · exact h
  · have hh := next_level hji
    rw [← hp] at hh
    unfold level at hl hh
    omega

theorem unique_arrival {i j : ℕ} (hp : pos (i+1) = pos (j+1)) (hl : level i = level j) :
    i = j := by
  rw [← shift_pos, ← shift_pos j,hl] at hp
  exact unique_time (shift_injective _ hp) hl

theorem mem_arrivals {t m : ℕ} {x : ℤ} :
    m ∈ arrivals t x ↔ x ∈ (fired t m).image (shift m) := by
  simp only [arrivals,mem_image,mem_filter,mem_range,fired_source]
  constructor
  · rintro ⟨i,⟨hi,hx⟩,rfl⟩
    exact ⟨pos i,⟨i,hi,rfl,rfl⟩,(shift_pos i).trans hx⟩
  · rintro ⟨y,⟨i,hi,rfl,rfl⟩,hx⟩
    exact ⟨i,⟨hi,(shift_pos i).symm.trans hx⟩,rfl⟩

theorem count_arrivals (t : ℕ) (x : ℤ) :
    (arrivals t x).card + (if x = 0 then 1 else 0) =
    visits t x + (if pos t = x then 1 else 0) := by
  rw [arrivals, card_image_of_injOn]
  · induction t with
    | zero => simp [eq_comm]
    | succ t ih =>
      rw [card_filter,sum_range_succ,visits_succ]
      rw [card_filter] at ih
      omega
  · intro i hi j hj he
    exact unique_arrival (((mem_filter.mp hi).2).trans (mem_filter.mp hj).2.symm) he


theorem closed_count {t : ℕ} (ht : pos t = 0) (x : ℤ) :
    (arrivals t x).card = visits t x := by
  have h := count_arrivals t x
  rw [ht] at h
  split_ifs at h <;> omega

/-- At a return, every used layer is a union of cycles of its own permutation. -/
theorem closed_layer {t : ℕ} (ht : pos t = 0) (m : ℕ) :
    (fired t m).image (shift m) = fired t m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    apply eq_of_subset_of_card_le
    · intro y hy
      have hm : m ∈ arrivals t y := mem_arrivals.mpr hy
      have hr : rank y < m := by
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact shift_rank (mem_fired.mp hx).1
      refine mem_fired.mpr ⟨hr,?_⟩
      by_contra! h
      have sub : Ioc (rank y) (height t y) ⊆ arrivals t y := by
        intro j hj
        obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hj
        rw [mem_arrivals,ih j (by omega)]
        exact mem_fired.mpr ⟨h₁,h₂⟩
      have he : Ioc (rank y) (height t y) = arrivals t y := by
        apply eq_of_subset_of_card_le sub
        rw [closed_count ht, Nat.card_Ioc,height]
        omega
      rw [← he,mem_Ioc] at hm
      omega
    · rw [card_image_of_injOn (shift_injective m).injOn]

theorem forward {t m : ℕ} {x : ℤ} (ht : pos t = 0) (hx : x ∈ fired t m) :
    shift m x ∈ fired t m := by
  simpa only [closed_layer ht] using (mem_image_of_mem (shift m) hx)

theorem down {t m : ℕ} {x : ℤ} (h : x ∈ fired t (m+1)) (hx : x ∈ box m) :
    x ∈ fired t m :=
  mem_fired.mpr ⟨mem_box.mp hx, Nat.le_of_succ_le (mem_fired.mp h).2⟩

/-- A box of depth n suffices until the (n+1)st departure from the origin. -/
theorem level_bound {t n : ℕ} (ht : visits t 0 ≤ n) :
    ∀ i < t, level i ≤ n := by
  induction t with
  | zero => intro i hi; omega
  | succ t ih =>
    specialize ih ((visits_mono (Nat.le_succ t) 0).trans ht)
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hit | rfl
    · exact ih i hit
    by_cases hx : pos i = 0
    · rw [visits_succ,ite_eq_left hx] at ht
      simpa [level,height,hx] using ht
    have sub : arrivals i (pos i) ⊆ Ioc (rank (pos i)) n := by
      intro j hj
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hj
      obtain ⟨hsi,hx'⟩ := mem_filter.mp hs
      exact mem_Ioc.mpr ⟨hx' ▸ target_rank s,ih s (mem_range.mp hsi)⟩
    have hb := card_le_card sub
    rw [Nat.card_Ioc] at hb
    have hc := count_arrivals i (pos i)
    rw [ite_eq_right hx,ite_eq_left rfl] at hc
    unfold level height
    omega

theorem count_fired (t m : ℕ) :
    ((range t).filter (fun i => level i = m)).card = (fired t m).card := by
  apply card_bij (fun i _ => pos i)
  · intro i hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    exact fired_source.mpr ⟨i,mem_range.mp h,h',rfl⟩
  · intro i hi j hj h
    exact unique_time h ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  · intro x hx
    obtain ⟨i,hi,hl,hp⟩ := fired_source.mp hx
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hl⟩,hp⟩

theorem time_eq {t n : ℕ} (ht : visits t 0 ≤ n) :
    t = ∑ m ∈ range (n+1), (fired t m).card := by
  have hm : Set.MapsTo level (↑(range t)) (↑(range (n+1))) :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (level_bound ht i (mem_range.mp hi)))
  simpa only [card_range,count_fired] using card_eq_sum_card_fiberwise hm

theorem box_sum (n : ℕ) : (∑ m ∈ range (n+1), (box m).card) = n*(n+1) := by
  simp only [size_box, mul_comm 2, ← sum_mul, sum_range_id_mul_two]
  rw [Nat.add_sub_cancel, Nat.mul_comm]

theorem upper {t n : ℕ} (ht : visits t 0 ≤ n) : t ≤ n*(n+1) := by
  have h : ∀ m : ℕ, (fired t m).card ≤ (box m).card :=
    fun _ => card_le_card (filter_subset _ _)
  exact (time_eq ht).trans_le ((sum_le_sum (fun m _ => h m)).trans_eq (box_sum n))


def stamp (t : ℕ) := (List.range t).filter (fun j => pos j == 0)

def time (n : ℕ) : Option ℕ := (stamp (n*(n+1)+1))[n]?

@[simp] theorem stamp_succ (t : ℕ) :
    stamp (t+1) = stamp t ++ if pos t = 0 then [t] else [] := by
  simp [stamp,List.range_succ,List.filter_singleton]

@[simp] theorem stamp_length (t : ℕ) : (stamp t).length = visits t 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [stamp_succ, List.length_append,ih,visits_succ]
    split <;> rfl

theorem index_stamp {t n x : ℕ} :
    (stamp t)[n]? = some x ↔ x < t ∧ pos x = 0 ∧ visits x 0 = n := by
  induction t with
  | zero => simp [stamp]
  | succ t ih =>
    rw [stamp_succ]
    by_cases hn : n < (stamp t).length
    · rw [List.getElem?_append_left hn,ih]
      rw [stamp_length] at hn
      constructor
      · rintro ⟨h,hx⟩
        exact ⟨by omega,hx⟩
      · rintro ⟨h,hx,he⟩
        have hxt : x ≠ t := fun e => by subst x; omega
        exact ⟨by omega,hx,he⟩
    rw [List.getElem?_append_right (le_of_not_gt hn),stamp_length]
    rw [stamp_length] at hn
    have tail : x < t+1 ∧ pos x = 0 ∧ visits x 0 = n ↔
        x = t ∧ pos t = 0 ∧ visits t 0 = n := by
      constructor
      · rintro ⟨h,hx,he⟩
        have e : x = t := by
          by_contra e
          have l : x+1 ≤ t := by omega
          have hh := visits_mono l 0
          rw [visits_succ,ite_eq_left hx] at hh
          omega
        subst x; exact ⟨rfl,hx,he⟩
      · rintro ⟨rfl,ht,he⟩
        exact ⟨Nat.lt_succ_self _,ht,he⟩
    rw [tail]
    by_cases ht : pos t = 0
    · rw [ite_eq_left ht]
      by_cases he : visits t 0 = n
      · simp [he,ht,eq_comm]
      · rw [List.getElem?_eq_none (by simp; omega)]
        simp [he]
    · simp [ht]

theorem index_time {n t : ℕ} :
    time n = some t ↔ pos t = 0 ∧ visits t 0 = n := by
  rw [time,index_stamp]
  exact ⟨fun h => h.2,fun h => ⟨Nat.lt_succ_of_le (upper h.2.le),h⟩⟩

theorem time_exists (n : ℕ) : ∃ t, time n = some t := by
  have h : n < (stamp (n*(n+1)+1)).length := by
    rw [stamp_length]
    by_contra! hv
    exact Nat.not_succ_le_self _ (upper hv)
  exact ⟨_, List.getElem?_eq_getElem h⟩

#print axioms closed_layer
#print axioms index_time
#print axioms time_exists

end VisitWalk
