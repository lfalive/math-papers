import FiniteOrderedLayerCount
namespace OddProjectionResearch
open Finset
open scoped RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1200000


theorem pivot_parity (A B : Finset ℝ) (x y t : ℝ)
    (hlt : x < t) (hgt : t < y) (ha : t ∈ A) (hb : t ∈ B)
    (hle : ∀ a ∈ A, a ≤ t) (hge : ∀ b ∈ B, t ≤ b)
    (h0 : ¬Odd (A.card + B.card)) (h1 : ¬Odd (insert x (insert y (A ∪ B))).card) :
    (x ∈ A ↔ y ∉ B) := by
  have hx : x ∉ B := fun hv => hlt.not_ge (hge x hv)
  have hy : y ∉ A := fun hv => hgt.not_ge (hle y hv)
  have he : A ∩ B = {t} := by
    ext a
    rw [mem_inter, mem_singleton]
    exact ⟨fun h => le_antisymm (hle _ h.1) (hge _ h.2), by rintro rfl;exact ⟨ha,hb⟩⟩
  have hc := card_union_add_card_inter A B
  rw [he,card_singleton] at hc
  rw [Nat.odd_iff] at h0 h1
  have hxy := (hlt.trans hgt).ne
  by_cases hx' : x ∈ A
  · refine iff_of_true hx' ?_
    intro hy'
    rw [insert_eq_of_mem (mem_union_right _ hy'),insert_eq_of_mem (mem_union_left _ hx')] at h1
    omega
  · refine iff_of_false hx' (fun hy' => ?_)
    have hu : x ∉ insert y (A ∪ B) := by simp [hx',hx,hxy]
    have hv : y ∉ A ∪ B := by simp [hy,hy']
    rw [card_insert_of_notMem hu,card_insert_of_notMem hv] at h1
    omega

theorem continuous_hit {P : Finset (ℝ × ℝ)} (hp : P.Nonempty)
    (f : ℝ → ℝ × ℝ → ℝ) (v : ℝ → ℝ)
    (hc : ∀ p, Continuous (fun θ => f θ p)) (hv : Continuous v)
    (hn : ∀ p, f Real.pi p = - f 0 p)
    (h : ∀ θ, ∃ p ∈ P, f θ p < v θ)
    (k : ∀ θ, ∃ p ∈ P, v θ < f θ p) :
    ∃ θ, v θ ∈ P.image (f θ) := by
  obtain ⟨p,hp',hh⟩ := exists_min_image P (f 0) hp
  obtain ⟨q,hq,hq'⟩ := h 0
  obtain ⟨r,hr,hr'⟩ := k Real.pi
  have h0 : f 0 p - v 0 ≤ 0 := sub_nonpos.mpr ((hh _ hq).trans hq'.le)
  have hπ : 0 ≤ f Real.pi p - v Real.pi := by
    rw [hn] at hr' ⊢
    linarith [hh _ hr]
  obtain ⟨θ,_,he⟩ := intermediate_value_Icc Real.pi_pos.le
    ((hc p).sub hv).continuousOn (show (0:ℝ) ∈ Set.Icc (f 0 p - v 0) (f Real.pi p - v Real.pi)
      from ⟨h0,hπ⟩)
  exact ⟨θ,mem_image.mpr ⟨p,hp',sub_eq_zero.mp he⟩⟩

#print axioms pivot_parity
#print axioms continuous_hit

theorem hit_closed (P : Finset (ℝ × ℝ)) (f : ℝ → ℝ × ℝ → ℝ) (v : ℝ → ℝ)
    (hc : ∀ p, Continuous (fun θ => f θ p)) (hv : Continuous v) :
    IsClosed {θ | v θ ∈ P.image (f θ)} := by
  have he : {θ | v θ ∈ P.image (f θ)} = ⋃ p ∈ P, {θ | f θ p = v θ} := by
    ext θ
    simp [mem_image]
  rw [he]
  exact isClosed_biUnion_finset fun p _ => isClosed_eq (hc p) hv

theorem hit_contradiction {E F : Set ℝ} (he : IsClosed E) (hf : IsClosed F)
    (h : ∀ t, t ∈ E ↔ t ∉ F) (he' : E.Nonempty) (hf' : F.Nonempty) : False := by
  have heq : E = Fᶜ := Set.ext h
  have ho : IsOpen E := heq.symm ▸ hf.isOpen_compl
  rcases isClopen_iff.mp (show IsClopen E from ⟨he,ho⟩) with e|e
  · exact he'.ne_empty e
  · obtain ⟨t,ht⟩ := hf'
    exact (h t).mp (by rw [e];trivial) ht

#print axioms hit_contradiction
end
end OddProjectionResearch
