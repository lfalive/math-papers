import MOrbit

open Finset Real CoverBound PrimePairSieve PrimePairSieve.Banks PrimePairSieve.PrimeBank
open scoped Classical
noncomputable section
namespace Pool

variable {X d p : ℕ} {S P : Finset ℕ} {δ : ℝ}

lemma hit_sub (h : Shell d S) (hx : d ≤ X) (hp : p ≤ X) :
    rows X d S ∩ shifts X p ⊆ (compatible d S p).biUnion (fun a => column X d a p) := by
  intro n hn
  obtain ⟨hr,hs⟩ := mem_inter.mp hn
  obtain ⟨a,ha,hf⟩ := mem_biUnion.mp hr
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hs
  have pr : Nat.Prime (p+q-p) := by simpa using (Nat.mem_primesLE.mp hq).2
  have he := usable h.pos hx (B:={p}) (by simpa using hp) (mem_singleton_self p) hf pr
  obtain ⟨hi,hc⟩ := mem_filter.mp hf
  exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,(mem_filter.mp he).2⟩,
    mem_filter.mpr ⟨hi,hc,pr⟩⟩

lemma hit_bound (h : Shell d S) (hx : d ≤ X) (hp : p ≤ X) (hc : p.Coprime d)
    (hδ : 0 < δ)
    (hw : ∀ a, (column X d a p).card * log X ≤ ((d.totient:ℝ)⁻¹+δ)*X) :
    (rows X d S ∩ shifts X p).card * log X ≤
    (compatible d S 1).card * ((d.totient:ℝ)⁻¹+δ) * X := by
  have hi := (card_le_card (hit_sub h hx hp)).trans card_biUnion_le
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (log_natCast_nonneg X)) ?_
  rw [Nat.cast_sum,sum_mul,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.cost hc)) (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun a _ => hw a

lemma hits (h : Shell d S) (hx : d ≤ X)
    (hc : (3*X).primesLE.card * log X ≤ 6*X)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ X) (hδ : 0 < δ)
    (hw : ∀ a p, p ≤ X → (column X d a p).card * log X ≤ ((d.totient:ℝ)⁻¹+δ)*X) :
    (∑ n ∈ rows X d S, (deg (shifts X) P n : ℝ)) * log X ≤
      ((P.card:ℝ) * ((compatible d S 1).card * ((d.totient:ℝ)⁻¹+δ)) + 6*d) * X := by
  rw [← count_hits,sum_mul]
  let y := (compatible d S 1).card * ((d.totient:ℝ)⁻¹+δ) * X
  have hy : 0 ≤ y := by unfold y; positivity
  have hb (p : ℕ) (ha : p ∈ P) :
      (rows X d S ∩ shifts X p).card * log X ≤ y + if p ≤ d then 6*(X:ℝ) else 0 := by
    split
    · have ht : (rows X d S ∩ shifts X p).card ≤ (3*X).primesLE.card :=
        (card_le_card inter_subset_right).trans card_image_le
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (log_natCast_nonneg _)).trans
        (by linarith)
    · rename_i hn
      have hcp := (hp _ ha).1.coprime_iff_not_dvd.mpr
        (fun hd => hn (Nat.le_of_dvd h.pos hd))
      rw [add_zero]
      exact hit_bound h hx (hp _ ha).2 hcp hδ (fun a => hw a p (hp _ ha).2)
  apply le_trans (sum_le_sum hb)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hs : (P.filter (fun p => p ≤ d)).card ≤ d := by
    have ht : P.filter (fun p => p ≤ d) ⊆ Icc 1 d := by
      intro p hp'
      have he := mem_filter.mp hp'
      exact mem_Icc.mpr ⟨(hp p he.1).1.pos,he.2⟩
    simpa using card_le_card ht
  unfold y
  linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (Nat.cast_nonneg (α:=ℝ) X)]

end Pool
