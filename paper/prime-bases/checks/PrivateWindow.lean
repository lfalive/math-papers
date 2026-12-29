import PrivateTargets
import PrivateExtract

namespace RecurrentBasis

open Finset Cube
open scoped Classical

@[irreducible] def ticks (M n : ℕ) : Finset ℕ :=
  ((range 6).image fun d => band n+3-d).filter fun j => M+10 ≤ j

def aims (M : ℕ) (h q : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (ticks M n).biUnion fun j => (range (h j)).image fun p => q j + p + 1

def cap (h : ℕ → ℕ) (n : ℕ) := h (band n+3)

def reserves (q : ℕ → ℕ) (n : ℕ) :=
  range (band n+4) ∪ (range (band n+4)).image q

def trouble (q : ℕ → ℕ) (n t : ℕ) :=
  insert (t/2) ((reserves q n).image fun y => t-y)

def marked (M : ℕ) (h q : ℕ → ℕ) (n : ℕ) :=
  (aims M h q n).biUnion (trouble q n)

def loss (M : ℕ) (h q : ℕ → ℕ) (n : ℕ) :=
  marked M h q n ∪ (marked M h q n).image fun a => n-a

noncomputable def pool (A : Set ℕ) (M : ℕ) (h q : ℕ → ℕ) (n : ℕ) :=
  row A n \ loss M h q n

variable {A : Set ℕ} {M n t x y j p : ℕ} {h q : ℕ → ℕ}

lemma scaled (hm : 0 < t) (hs : t ≤ 2^j*n) : band t ≤ band n + j := by
  have h' := Nat.mul_lt_mul_of_pos_left (band_hi n) (Nat.two_pow_pos j)
  rw [← pow_add] at h'
  have hb : band t < j+(band n+1) :=
    (Nat.log_lt_iff_lt_pow (b := 2) (by decide) hm.ne').mpr (hs.trans_lt h')
  omega

lemma nearby (hn : 0 < n) (ht : Target M h q t) (hl : n ≤ 4*t) (hu : t ≤ 8*n) :
    band t ∈ ticks M n := by
  have hb := ht.2.1
  have h1 := scaled (n := t) (j := 2) hn hl
  have h2 := scaled (n := n) (j := 3) (show 0 < t by omega) hu
  unfold ticks
  exact mem_filter.mpr ⟨mem_image.mpr
    ⟨band n+3-band t,mem_range.mpr (by omega),by omega⟩,ht.1⟩

lemma aimed (hn : 0 < n) (ht : Target M h q t) (hl : n ≤ 4*t) (hu : t ≤ 8*n) :
    t ∈ aims M h q n := by
  have hv := nearby hn ht hl hu
  obtain ⟨_,h1,h2⟩ := ht
  rw [aims,mem_biUnion]
  refine ⟨band t,hv,?_⟩
  rw [mem_image]
  exact ⟨t-q (band t)-1,mem_range.mpr (by omega),by omega⟩

lemma ticks_hi (hj : j ∈ ticks M n) : j ≤ band n + 3 := by
  unfold ticks at hj
  obtain ⟨d,_,rfl⟩ := mem_image.mp (mem_filter.mp hj).1
  omega

lemma reserves_count : (reserves q n).card ≤ 2*(band n+4) := by
  apply (card_union_le _ _).trans
  have hle := card_image_le (s := range (band n+4)) (f := q)
  rw [card_range] at *
  omega

lemma trouble_count : (trouble q n t).card ≤ 3*(band n+4) := by
  apply (card_insert_le _ _).trans
  have hh := (card_image_le (s := reserves q n) (f := fun y => t-y)).trans reserves_count
  omega

lemma clear_ends (hx : x ∈ pool A M h q n) :
    x ∈ A ∧ n-x ∈ A ∧ x ≤ n ∧ n ≤ 4*x ∧ n ≤ 4*(n-x) ∧
    x ∉ marked M h q n ∧ n-x ∉ marked M h q n := by
  rw [pool,mem_sdiff,loss,mem_union,mem_image] at hx
  obtain ⟨hr,hl⟩ := hx
  obtain ⟨hp,ha,hb,hc,hd⟩ := mem_filter.mp hr
  have hh := mem_range.mp hp
  refine ⟨ha,hb,by omega,hd,by omega,fun he => hl (.inl he),?_⟩
  exact fun he => hl (.inr ⟨_,he,by omega⟩)

namespace Schedule

variable (hs : Schedule A M h q)

include hs

lemma aim_count : (aims M h q n).card ≤ 6*cap h n := by
  have ht : (ticks M n).card ≤ 6 := by
    unfold ticks
    apply (card_le_card (filter_subset _ _)).trans
    apply card_image_le.trans
    rw [card_range]
  apply le_trans _ (Nat.mul_le_mul_right (cap h n) ht)
  apply manyUnion
  intro j hj
  apply card_image_le.trans
  rw [card_range]
  exact hs.mono (ticks_hi hj)

lemma loss_count : (loss M h q n).card ≤ 36*cap h n*(band n+4) := by
  have hh : (marked M h q n).card ≤ 6*cap h n*(3*(band n+4)) := by
    apply le_trans _ (Nat.mul_le_mul_right _ hs.aim_count)
    exact manyUnion _ _ _ (fun _ _ => trouble_count)
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add hh (card_image_le.trans hh)).trans
  exact le_of_eq (by ring)

lemma plenty (hn : M ≤ n) (he : Even n) :
    (width (cap h n))^2*2^(width (cap h n))*(2*(band n+3)) ≤
      (pool A M h q n).card := by
  let D := width (cap h n)
  have hh := hs.big n hn he
  change (40*cap h n + 10 + 2*D^2*2^D) * (band n+4) ≤ (row A n).card at hh
  have general (X Y : Finset ℕ) : X.card ≤ (X \ Y).card + Y.card := by
    apply le_trans (card_le_card (s := X) (t := (X \ Y) ∪ Y) ?_) (card_union_le _ _)
    simp
  have hc : (row A n).card ≤ (pool A M h q n).card + (loss M h q n).card :=
    general _ _
  have hle : D^2*2^D*(2*(band n+3)) + 36*cap h n*(band n+4) ≤
      (40*cap h n + 10 + 2*D^2*2^D) * (band n+4) := by
    calc
      _ ≤ D^2*2^D*(2*(band n+4)) + 36*cap h n*(band n+4) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
      _ = (36*cap h n + 2*D^2*2^D) * (band n+4) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hmax := hle.trans (hh.trans hc)
  have hl := hs.loss_count (n := n)
  change D^2*2^D*(2*(band n+3)) ≤ _
  omega

lemma reserve_hit (hn : 0 < n) (ht : Target M h q t) (hl : n ≤ 4*t) (hu : t ≤ 8*n)
    (hy : y ≤ t) (hf : Forced M q y) : y ∈ reserves q n := by
  have hb := ticks_hi (nearby hn ht hl hu)
  rcases hf with hy'|⟨j,hj,rfl⟩
  · have hk := ht.1
    exact mem_union.mpr (.inl (mem_range.mpr (by omega)))
  have hle := band_mono ((hs.key j hj).lo.trans hy)
  rw [band_pow] at hle
  exact mem_union.mpr (.inr (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩))

lemma no_reserve (hn : 0 < n) (hx : n ≤ 4*x) (hm : x ∉ marked M h q n)
    (ht : Target M h q (x+y)) (hu : x+y ≤ 8*n) : ¬Forced M q y := by
  have hl : n ≤ 4*(x+y) := by omega
  intro hf
  have hh := hs.reserve_hit hn ht hl hu (by omega) hf
  apply hm
  rw [marked,mem_biUnion]
  refine ⟨x+y,aimed hn ht hl hu,?_⟩
  rw [trouble,mem_insert,mem_image]
  exact .inr ⟨y,hh,by omega⟩

lemma off_mark (hn : 0 < n) (hx : n ≤ 4*x) (hx' : x ≤ n) (hm : x ∉ marked M h q n) :
    ¬Blocked M h q x := by
  rintro ⟨y,_,hf,ht,hp⟩
  have hu := hs.blockedSize hf ht hp
  exact hs.no_reserve hn hx hm ht (by omega) hf

end Schedule

end RecurrentBasis
