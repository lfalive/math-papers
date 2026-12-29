import Mathlib

namespace DigitRows

private theorem aux {α : Type*} (I : Finset α) (Q : α → Prop) [DecidablePred Q] :
    (I.filter Q).card = ∑ x ∈ I, if Q x then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp

/-- Averaging only over high labels. A favorable row can be determined
by an arbitrary subsequent rule on the low labels. -/
theorem collision {Ω ι : Type*} [Fintype Ω] (P : ι → Ω → Prop)
    [∀ i x, Decidable (P i x)] (bad : Finset ι) (m h : ℕ)
    (hP : ∀ i ∈ bad, (Finset.univ.filter (P i)).card * m ≤ Fintype.card Ω * h) :
    (∑ x : Ω, (bad.filter fun i => P i x).card) * m ≤
      bad.card * (Fintype.card Ω * h) := by
  have he : (∑ x : Ω, (bad.filter fun i => P i x).card) =
      ∑ i ∈ bad, (Finset.univ.filter (P i)).card := by
    simp only [aux]
    exact Finset.sum_comm
  rw [he,Finset.sum_mul]
  simpa using (Finset.sum_le_sum hP)

theorem findOne {Ω ι : Type*} [Fintype Ω] [Nonempty Ω]
    (cost : ι → Ω → ℝ) (b : ι → ℝ) (B : Finset ι)
    (nonneg : ∀ i x, 0 ≤ cost i x)
    (avg : ∀ i ∈ B, ∑ x, cost i x ≤ Fintype.card Ω * b i)
    (small : ∑ i ∈ B, b i < 1) :
    ∃ x, ∀ i ∈ B, cost i x ≤ 1 := by
  by_contra! h
  have h1 : ∀ x, (1 : ℝ) ≤ ∑ i ∈ B, cost i x := by
    intro x
    obtain ⟨i,hi,hb⟩ := h x
    exact hb.le.trans (Finset.single_le_sum (f := fun j => cost j x)
      (fun j _ => nonneg j x) hi)
  have h2 := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h1 x)
  rw [Finset.sum_comm] at h2
  have h3 := h2.trans (Finset.sum_le_sum avg)
  rw [← Finset.mul_sum] at h3
  have hp : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have ht := mul_lt_mul_of_pos_left small hp
  simp at h3 ht
  exact ht.not_ge h3

/-- An infinite table from finite averages, with no independence assumption
between blocks and no probability measure on an infinite product. -/
theorem allBlocks {ι T : Type*} [TopologicalSpace T] [CompactSpace T]
    (loss : ι → T → ℝ) (b : ι → ℝ)
    (nn : ∀ i x, 0 ≤ loss i x)
    (closed : ∀ i, IsClosed {x | loss i x ≤ 1})
    (small : ∀ B : Finset ι, ∑ i ∈ B, b i < 1)
    (avg : ∀ B : Finset ι, ∃ (k : ℕ) (e : Fin (k+1) → T),
      ∀ i ∈ B, ∑ x, loss i (e x) ≤ (k+1 : ℕ) * b i) :
    ∃ x, ∀ i, loss i x ≤ 1 := by
  have ht := isCompact_univ.inter_iInter_nonempty (fun i => {x | loss i x ≤ 1}) closed
  suffices h : ∀ B : Finset ι,
      (Set.univ ∩ ⋂ i ∈ B, {x | loss i x ≤ 1}).Nonempty by
    obtain ⟨x,_,hx⟩ := ht h
    exact ⟨x,Set.mem_iInter.mp hx⟩
  intro B
  obtain ⟨k,e,he⟩ := avg B
  obtain ⟨u,hu⟩ := findOne (fun i x => loss i (e x)) b B (fun _ _ => nn _ _)
    (by simpa using he) (small B)
  exact ⟨e u,Set.mem_univ _,Set.mem_iInter₂.mpr hu⟩

end DigitRows
#print axioms DigitRows.collision
#print axioms DigitRows.findOne
#print axioms DigitRows.allBlocks
