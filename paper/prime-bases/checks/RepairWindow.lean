import RepairKeep

namespace RecurrentBasis.Repair

open Finset Cube
open scoped Classical
noncomputable section

@[irreducible] def stages (h q : ℕ → ℕ) (n : ℕ) := (range (top n+1)).biUnion (Wide.stage h q)

def tall (h : ℕ → ℕ) (n : ℕ) := h (top n)

def fixed (D : Set ℕ) (q : ℕ → ℕ) (n : ℕ) :=
  upto D (horizon n) ∪ (range (top n+1) ∪ (range (top n+1)).image q)

def danger (D : Set ℕ) (q : ℕ → ℕ) (n t : ℕ) :=
  insert (t/2) ((fixed D q n).image fun y => t-y)

def trim (D : Set ℕ) (h q : ℕ → ℕ) (n : ℕ) :=
  (stages h q n).biUnion (danger D q n)

def erased (D : Set ℕ) (h q : ℕ → ℕ) (n : ℕ) :=
  trim D h q n ∪ (trim D h q n).image fun a => n-a

def pool (A D : Set ℕ) (h q : ℕ → ℕ) (n : ℕ) :=
  Wide.rows A n \ erased D h q n

variable {A D : Set ℕ} {M n t x y j p : ℕ} {h q : ℕ → ℕ}

lemma covered (ht : Target M h q t) (hu : t ≤ horizon n) : t ∈ stages h q n := by
  unfold stages
  exact mem_biUnion.mpr ⟨band t,mem_range.mpr (Nat.lt_succ_of_le (band_mono hu)),Wide.targetAt ht⟩

lemma danger_count : (danger D q n t).card ≤ risk D n := by
  have hle := card_image_le (s := range (top n+1)) (f := q)
  have h1 := card_union_le (range (top n+1)) ((range (top n+1)).image q)
  have h2 := card_union_le (upto D (horizon n))
    (range (top n+1) ∪ (range (top n+1)).image q)
  rw [card_range] at hle h1
  apply (card_insert_le _ _).trans
  apply (Nat.add_le_add_right card_image_le 1).trans
  unfold fixed risk
  omega

lemma clear_ends (hx : x ∈ pool A D h q n) :
    x ∈ A ∧ n-x ∈ A ∧ x ≤ n ∧ x ∉ trim D h q n ∧ n-x ∉ trim D h q n := by
  rw [pool,mem_sdiff,erased,mem_union,mem_image] at hx
  obtain ⟨hr,hl⟩ := hx
  obtain ⟨hp,ha,hb,_⟩ := mem_filter.mp hr
  have hh := mem_range.mp hp
  exact ⟨ha,hb,by omega,fun he => hl (.inl he),fun he => hl (.inr ⟨_,he,by omega⟩)⟩

namespace Schedule

variable (hs : Schedule A D M h q)

include hs

lemma stage_count (hj : j ≤ top n) : (Wide.stage h q j).card ≤ tall h n := by
  apply card_image_le.trans
  rw [card_range]
  exact hs.mono hj

lemma all_count : (stages h q n).card ≤ (top n+1)*tall h n := by
  unfold stages
  have ht := manyUnion (range (top n+1)) (Wide.stage h q) (tall h n)
    (fun _ hj => hs.stage_count (Nat.le_of_lt_succ (mem_range.mp hj)))
  rw [card_range] at ht
  exact ht

lemma pair_count (hx : x ≤ n) : (Wide.pairStages h q x).card ≤ 2*tall h n := by
  have hh := band_mono hx
  have ht : band n + 1 ≤ top n := by
    by_cases hn : n=0
    · subst n
      decide
    have hl := band_lo (show 0 < n by omega)
    have hp := padding n
    have h := band_mono (show 2^(band n+1) ≤ horizon n by rw [pow_succ]; omega)
    rwa [band_pow] at h
  apply (card_union_le _ _).trans
  rw [two_mul]
  exact Nat.add_le_add (hs.stage_count (by omega)) (hs.stage_count (by omega))

lemma erased_count : (erased D h q n).card ≤ 2*tall h n*(top n+1)*risk D n := by
  have hh : (trim D h q n).card ≤ (top n+1)*tall h n*risk D n := by
    apply le_trans _ (Nat.mul_le_mul_right _ hs.all_count)
    exact manyUnion _ _ _ (fun _ _ => danger_count)
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add hh (card_image_le.trans hh)).trans
  exact le_of_eq (by ring)

lemma cost (hn : M ≤ n) (he : Even n) (hno : ¬Sum D n) :
    let w := width (tall h n)
    w * (w*(top n+1)) * (w^2*2^w*(2*(band n+3))) ≤ (pool A D h q n).card := by
  let w := width (tall h n)
  have hh := hs.required n hn he hno
  change (2*tall h n+2*w^4*2^w)*(top n+1)*risk D n ≤ (Wide.rows A n).card at hh
  have general (X Y : Finset ℕ) : X.card ≤ (X \ Y).card + Y.card := by
    apply le_trans (card_le_card (s := X) (t := (X \ Y) ∪ Y) ?_) (card_union_le _ _)
    simp
  have hc : (Wide.rows A n).card ≤ (pool A D h q n).card + (erased D h q n).card := general _ _
  have hband := below n
  have hle : w * (w*(top n+1)) * (w^2*2^w*(2*(band n+3))) + 2*tall h n*(top n+1)*risk D n ≤
      (2*tall h n+2*w^4*2^w)*(top n+1)*risk D n := by
    calc
      _ ≤ w * (w*(top n+1)) * (w^2*2^w*(2*risk D n)) + 2*tall h n*(top n+1)*risk D n :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (by unfold risk; omega))) _
      _ = _ := by ring
  have hmax := hle.trans (hh.trans hc)
  have hl := hs.erased_count (n := n)
  change w * (w*(top n+1)) * (w^2*2^w*(2*(band n+3))) ≤ _
  omega

lemma fixed_hit (ht : Target M h q t) (hu : t ≤ horizon n)
    (hy : y ≤ t) (hf : Locked D M q y) : y ∈ fixed D q n := by
  have hb : band t ≤ top n := band_mono hu
  rcases hf with ha|hy'|⟨j,hj,rfl⟩
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),ha⟩))
  · have hk := ht.1
    exact mem_union.mpr (.inr (mem_union.mpr (.inl (mem_range.mpr (by omega)))))
  have hle := band_mono ((hs.key j hj).lo.trans hy)
  rw [band_pow] at hle
  exact mem_union.mpr (.inr (mem_union.mpr (.inr
    (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩))))

lemma no_fixed (hm : x ∉ trim D h q n)
    (ht : Target M h q (x+y)) (hu : x+y ≤ horizon n) : ¬Locked D M q y := by
  intro hf
  have hh := hs.fixed_hit ht hu (by omega) hf
  apply hm
  rw [trim,mem_biUnion]
  refine ⟨x+y,covered ht hu,?_⟩
  rw [danger,mem_insert,mem_image]
  exact .inr ⟨y,hh,by omega⟩

lemma free (hx : x ≤ n) (hm : x ∉ trim D h q n) : ¬Bad D M h q x := by
  rintro ⟨y,_,hf,ht,hp⟩
  exact hs.no_fixed hm ht (hs.blockedSize hf ht hp hx) hf

end Schedule
end
end RecurrentBasis.Repair
