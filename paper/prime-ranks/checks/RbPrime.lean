import RbLine
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log

open Finset
namespace RankSpacing

def oddPrimes (n : ℕ) := (Ico 3 n).filter Nat.Prime
def good (n : ℕ) := (oddPrimes n).filter fun p => n-p∈oddPrimes n
def idx (P : Finset ℕ) (x : ℕ) := (P.filter (· < x)).card
def ranks (n : ℕ) := (good n).image (idx (oddPrimes n))
def digits (n : ℕ) := Nat.log 2 n + 1

variable {n X : ℕ} {P : Finset ℕ}

theorem idx_strict {x y : ℕ} (hx : x∈P) (h : x<y) : idx P x < idx P y := by
  apply card_lt_card
  constructor
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h1,h2.trans h⟩
  · intro he
    exact (lt_irrefl x) (mem_filter.mp (he (mem_filter.mpr ⟨hx,h⟩))).2

theorem idx_inj (P : Finset ℕ) : Set.InjOn (idx P) ↑P := by
  intro x hx y hy e
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim ((idx_strict hx h).ne e)
  · exact h
  · exact False.elim ((idx_strict hy h).ne e.symm)

theorem idx_lt {x : ℕ} (hx : x ∈ P) : idx P x < P.card := by
  apply card_lt_card
  exact ⟨filter_subset _ _,fun h => (lt_irrefl x) (mem_filter.mp (h hx)).2⟩

theorem is_good {p : ℕ} (hp : p∈good n) :
    p∈oddPrimes n ∧ p≤n ∧ (n-p).Prime ∧ n-p∈good n := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  have h := (mem_Ico.mp (mem_filter.mp ha).1).2.le
  exact ⟨ha,h,(mem_filter.mp hb).2,mem_filter.mpr ⟨hb,by rwa [Nat.sub_sub_self h]⟩⟩

theorem ranks_count (n : ℕ) : (ranks n).card=(good n).card := by
  apply card_image_of_injOn
  exact (idx_inj _).mono (fun p hp => (is_good hp).1)

theorem primes_mono (h : n≤X) : oddPrimes n ⊆ oddPrimes X := by
  intro p hp
  obtain ⟨hx,hp⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_Ico.mp hx
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨ha,hb.trans_le h⟩,hp⟩

theorem rank_extend (h : n≤X) {p : ℕ} (hp : p∈oddPrimes n) :
    idx (oddPrimes n) p = idx (oddPrimes X) p := by
  unfold idx
  congr 1
  apply Subset.antisymm (filter_subset_filter _ (primes_mono h))
  intro q hq
  obtain ⟨ht,h1⟩ := mem_filter.mp hq
  obtain ⟨hu,hv⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp hu).1,
    h1.trans (mem_Ico.mp (mem_filter.mp hp).1).2⟩,hv⟩,h1⟩

theorem rank_top (h : n≤X) : ranks n ⊆ range (oddPrimes X).card := by
  intro i hi
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  have hv := (is_good hp).1
  rw [mem_range,rank_extend h hv]
  exact idx_lt (primes_mono h hv)

def pre (X : ℕ) (U : Finset ℕ) :=
  (oddPrimes X).filter fun p => idx (oddPrimes X) p ∈ U

theorem pre_hit (h : n≤X) {U : Finset ℕ} (hu : U ⊆ ranks n) :
    (pre X U).card=U.card ∧ pre X U ⊆ good n := by
  have he (u : ℕ) (hus : u∈U) :
      ∃ p∈good n, idx (oddPrimes X) p=u := by
    obtain ⟨p,hp,e⟩ := mem_image.mp (hu hus)
    exact ⟨p,hp,(rank_extend h (is_good hp).1).symm.trans e⟩
  constructor
  · have hi : (pre X U).image (idx (oddPrimes X)) = U := by
      ext i
      constructor
      · intro ht
        obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
        exact (mem_filter.mp hp).2
      · intro hs
        obtain ⟨p,hp,rfl⟩ := he i hs
        exact mem_image.mpr ⟨p,mem_filter.mpr ⟨primes_mono h (is_good hp).1,hs⟩,rfl⟩
    exact (card_image_of_injOn ((idx_inj _).mono
      (show ↑(pre X U) ⊆ (↑(oddPrimes X) : Set ℕ) from fun _ hp => (mem_filter.mp hp).1))).symm.trans
      (congrArg Finset.card hi)
  · intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    obtain ⟨q,hq,hc⟩ := he _ hb
    rwa [←idx_inj _ (primes_mono h (is_good hq).1) ha hc]

end RankSpacing

#print axioms RankSpacing.idx_strict
#print axioms RankSpacing.idx_inj
#print axioms RankSpacing.idx_lt
#print axioms RankSpacing.is_good
#print axioms RankSpacing.ranks_count
#print axioms RankSpacing.primes_mono
#print axioms RankSpacing.rank_extend
#print axioms RankSpacing.rank_top
#print axioms RankSpacing.pre_hit
