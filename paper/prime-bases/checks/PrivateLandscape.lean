import PrivateGaps
import PrivateWindow

namespace RecurrentBasis.Wide

open Finset Cube
open scoped Classical

def stage (h q : ℕ → ℕ) (j : ℕ) :=
  (range (h j)).image fun p => q j + p + 1

def allStages (h q : ℕ → ℕ) (n : ℕ) :=
  (range (band n+6)).biUnion (stage h q)

def pairStages (h q : ℕ → ℕ) (a : ℕ) :=
  stage h q (band a) ∪ stage h q (band a+1)

def tall (h : ℕ → ℕ) (n : ℕ) := h (band n+5)

def fixed (q : ℕ → ℕ) (n : ℕ) :=
  range (band n+6) ∪ (range (band n+6)).image q

def danger (q : ℕ → ℕ) (n t : ℕ) :=
  insert (t/2) ((fixed q n).image fun y => t-y)

def trim (h q : ℕ → ℕ) (n : ℕ) :=
  (allStages h q n).biUnion (danger q n)

def erased (h q : ℕ → ℕ) (n : ℕ) :=
  trim h q n ∪ (trim h q n).image fun a => n-a

noncomputable def pool (A : Set ℕ) (h q : ℕ → ℕ) (n : ℕ) :=
  rows A n \ erased h q n

variable {A : Set ℕ} {M n t x y j p : ℕ} {h q : ℕ → ℕ}

lemma targetAt (ht : Target M h q t) : t ∈ stage h q (band t) := by
  obtain ⟨_,h1,h2⟩ := ht
  exact mem_image.mpr ⟨t-q (band t)-1,mem_range.mpr (by omega),by omega⟩

lemma below (ht : Target M h q t) (hu : t ≤ 32*n) : band t ≤ band n+5 := by
  have hh := ht.2.1
  exact scaled (j := 5) (by omega) hu

lemma globalTarget (ht : Target M h q t) (hu : t ≤ 32*n) : t ∈ allStages h q n :=
  mem_biUnion.mpr ⟨band t,mem_range.mpr (Nat.lt_succ_of_le (below ht hu)),targetAt ht⟩

lemma localTarget (ht : Target M h q (x+y)) (hy : y ≤ x) :
    x+y ∈ pairStages h q x := by
  have hh := ht.2.1
  have hl := band_mono (show x ≤ x+y by omega)
  have hu := scaled (j := 1) (n := x) (t := x+y) (by omega) (by omega)
  have hb := targetAt ht
  rcases (show band (x+y) = band x ∨ band (x+y) = band x+1 by omega) with e|e
  · rw [e] at hb
    exact mem_union.mpr (.inl hb)
  rw [e] at hb
  exact mem_union.mpr (.inr hb)

lemma fixed_count : (fixed q n).card ≤ 2*(band n+6) := by
  apply (card_union_le _ _).trans
  have hle := card_image_le (s := range (band n+6)) (f := q)
  rw [card_range] at *
  omega

lemma danger_count : (danger q n t).card ≤ 3*(band n+6) := by
  apply (card_insert_le _ _).trans
  have hh := (card_image_le (s := fixed q n) (f := fun y => t-y)).trans fixed_count
  omega

lemma clear_ends (hx : x ∈ pool A h q n) :
    x ∈ A ∧ n-x ∈ A ∧ x ≤ n ∧ x ∉ trim h q n ∧ n-x ∉ trim h q n := by
  rw [pool,mem_sdiff,erased,mem_union,mem_image] at hx
  obtain ⟨hr,hl⟩ := hx
  obtain ⟨hp,ha,hb,_⟩ := mem_filter.mp hr
  have hh := mem_range.mp hp
  exact ⟨ha,hb,by omega,fun he => hl (.inl he),fun he => hl (.inr ⟨_,he,by omega⟩)⟩

namespace Schedule

variable (hs : Schedule A M h q)

include hs

lemma stage_count (hj : j ≤ band n+5) : (stage h q j).card ≤ tall h n := by
  apply card_image_le.trans
  rw [card_range]
  exact hs.mono hj

lemma all_count : (allStages h q n).card ≤ (band n+6)*tall h n := by
  have ht := manyUnion (range (band n+6)) (stage h q) (tall h n)
    (fun _ hj => hs.stage_count (Nat.le_of_lt_succ (mem_range.mp hj)))
  rw [card_range] at ht
  exact ht

lemma pair_count (hx : x ≤ n) : (pairStages h q x).card ≤ 2*tall h n := by
  have hh := band_mono hx
  apply (card_union_le _ _).trans
  rw [two_mul]
  exact Nat.add_le_add (hs.stage_count (by omega)) (hs.stage_count (by omega))

lemma erased_count : (erased h q n).card ≤ 6*tall h n*(band n+6)^2 := by
  have hh : (trim h q n).card ≤ (band n+6)*tall h n*(3*(band n+6)) := by
    apply le_trans _ (Nat.mul_le_mul_right _ hs.all_count)
    exact manyUnion _ _ _ (fun _ _ => danger_count)
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add hh (card_image_le.trans hh)).trans
  exact le_of_eq (by ring)

lemma cost (hn : M ≤ n) (he : Even n) :
    let D := width (tall h n)
    D * (D*(band n+6)) * (D^2*2^D*(2*(band n+3))) ≤ (pool A h q n).card := by
  let D := width (tall h n)
  have hh := hs.big n hn he
  change (200 + 40*tall h n + 2*D^4*2^D) * (band n+6)^2 ≤ (rows A n).card at hh
  have general (X Y : Finset ℕ) : X.card ≤ (X \ Y).card + Y.card := by
    apply le_trans (card_le_card (s := X) (t := (X \ Y) ∪ Y) ?_) (card_union_le _ _)
    simp
  have hc : (rows A n).card ≤ (pool A h q n).card + (erased h q n).card := general _ _
  have hle : D * (D*(band n+6)) * (D^2*2^D*(2*(band n+3))) + 6*tall h n*(band n+6)^2 ≤
      (200 + 40*tall h n + 2*D^4*2^D) * (band n+6)^2 := by
    calc
      _ ≤ D * (D*(band n+6)) * (D^2*2^D*(2*(band n+6))) + 6*tall h n*(band n+6)^2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) _
      _ = (6*tall h n + 2*D^4*2^D) * (band n+6)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hmax := hle.trans (hh.trans hc)
  have hl := hs.erased_count (n := n)
  change D * (D*(band n+6)) * (D^2*2^D*(2*(band n+3))) ≤ _
  omega

lemma fixed_hit (ht : Target M h q t) (hu : t ≤ 32*n)
    (hy : y ≤ t) (hf : Forced M q y) : y ∈ fixed q n := by
  have hb := below ht hu
  rcases hf with hy'|⟨j,hj,rfl⟩
  · have hk := ht.1
    exact mem_union.mpr (.inl (mem_range.mpr (by omega)))
  have hle := band_mono ((hs.key j hj).lo.trans hy)
  rw [band_pow] at hle
  exact mem_union.mpr (.inr (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩))

lemma no_fixed (hm : x ∉ trim h q n)
    (ht : Target M h q (x+y)) (hu : x+y ≤ 32*n) : ¬Forced M q y := by
  intro hf
  have hh := hs.fixed_hit ht hu (by omega) hf
  apply hm
  rw [trim,mem_biUnion]
  refine ⟨x+y,globalTarget ht hu,?_⟩
  rw [danger,mem_insert,mem_image]
  exact .inr ⟨y,hh,by omega⟩

lemma free (hx : x ≤ n) (hm : x ∉ trim h q n) : ¬Blocked M h q x := by
  rintro ⟨y,_,hf,ht,hp⟩
  have hu := hs.blockedSize hf ht hp
  exact hs.no_fixed hm ht (by omega) hf

end Schedule

end RecurrentBasis.Wide
