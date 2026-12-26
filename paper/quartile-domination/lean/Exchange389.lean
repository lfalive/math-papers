import Forbid389
import Cut389
open SimpleGraph Finset
namespace WoW389

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem nbr_cnt (v : V) (D : Finset V) : (G.neighborFinset v ∩ D).card = cnt G v D := by
  unfold cnt
  exact congrArg card (by ext; simp [and_comm])

theorem meet_eq (D : Finset V) (v : V) : meet D (fun x => G.neighborFinset x) v = D.filter (G.Adj v) := by
  ext a
  simp [meet,G.adj_comm (v := v)]

omit [Fintype V] in
theorem cnt_sdiff {A K : Finset V} (hk : K ⊆ A) (v : V) :
    cnt G v (A \ K) + cnt G v K = cnt G v A := by
  have he : (A \ K).filter (G.Adj v) = (A.filter (G.Adj v)) \ (K.filter (G.Adj v)) := by
    ext a
    simp only [mem_filter,mem_sdiff]
    tauto
  unfold cnt
  have hs := filter_subset_filter (G.Adj v) hk
  rw [he,card_sdiff_of_subset hs,Nat.sub_add_cancel (card_le_card hs)]

theorem exchange {A P J : Finset V} (hj : J ⊆ A)
    (hhigh : ∀ v ∈ P, 5 ≤ cnt G v A)
    (hlow : ∀ v ∈ Aᶜ \ P, 2 ≤ cnt G v (A \ J))
    (h : J.card + 2*P.card < edges G J P) :
    gamma G < A.card := by
  have he : edges G J P = volume J P (fun x => G.neighborFinset x) :=
    sum_congr rfl (fun v _ => (nbr_cnt G v P).symm)
  rw [he] at h
  obtain ⟨K,hk,D,w⟩ := choose_witness J P (fun x => G.neighborFinset x) (dense _ _ _ h)
  have hk' := hk.trans hj
  have hd : dominates G ((A \ K) ∪ D) := by
    intro v hv
    have hd' : v ∉ D := fun h => hv (mem_union_right _ h)
    by_cases ha : v ∈ A
    · have hmem : v ∈ K := by
        by_contra h
        exact hv (mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩))
      have ht := w.hit v hmem
      rw [nbr_cnt] at ht
      exact ht.trans (cnt_mono G _ subset_union_right)
    apply le_trans _ (cnt_mono G _ subset_union_left)
    by_cases ht : v ∈ P
    · have h₃ := w.three ht hd'
      rw [meet_eq] at h₃
      change cnt G v K ≤ 3 at h₃
      have := hhigh v ht
      have := cnt_sdiff G hk' v
      omega
    · exact (hlow v (mem_sdiff.mpr ⟨mem_compl.mpr ha,ht⟩)).trans
        (cnt_mono G _ (sdiff_subset_sdiff Subset.rfl hk))
  have hl := (bound G hd).trans (card_union_le _ _)
  rw [card_sdiff_of_subset hk'] at hl
  have := w.size
  have := card_le_card hk'
  omega
end WoW389
#print axioms WoW389.exchange
