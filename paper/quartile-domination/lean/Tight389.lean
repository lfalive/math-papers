import Quart389
open Finset SimpleGraph
namespace WoW389
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def fails := mult G * (quart G + (low G).card) ≤ gamma G

theorem tight4 (hn : 2 < Fintype.card V) (hq : quart G = 4)
    (hm : 3 ≤ mult G) (hf : fails G) :
    low G = ∅ ∧ Fintype.card V = 8 * mult G ∧ gamma G = 4 * mult G ∧
    freq G 3 = mult G ∧ freq G 4 = mult G := by
  have hv := quart_range G hn
  have hg := twice_gamma G
  unfold fails at hf
  rw [hq,mul_add,mul_comm _ 4] at hf
  rw [hq] at hv
  have ha := Nat.mul_le_mul_right (low G).card hm
  have hz : (low G).card = 0 := by omega
  have hn' : Fintype.card V = 8 * mult G := by omega
  have hg' : gamma G = 4 * mult G := by omega
  refine ⟨card_eq_zero.mp hz,hn',hg',?_⟩
  let F := fun d => (univ : Finset V).filter fun v => G.degree v = d
  have ht := quart_count G hn
  rw [hq] at ht
  have sub : (univ.filter fun v => G.degree v ≤ 4) ⊆ low G ∪ (F 3 ∪ F 4) := by
    intro v hv
    have := (mem_filter.mp hv).2
    simp only [F,low,mem_union,mem_filter,mem_univ,true_and]
    omega
  have hj := (ht.trans (card_le_card sub)).trans (card_union_le _ _)
  have hk := card_union_le (F 3) (F 4)
  change _ ≤ freq G 3 + freq G 4 at hk
  have := freq_le G 3
  have := freq_le G 4
  omega

omit [DecidableEq V] in
theorem high_only (hz : low G = ∅) (v : V) : 3 ≤ G.degree v := by
  by_contra! h
  have h' : v ∈ low G := mem_filter.mpr ⟨mem_univ v,by omega⟩
  simp [hz] at h'

theorem max_bound (hz : low G = ∅) {A : Finset V} (h : maximal G A) :
    gamma G ≤ A.card := by
  simpa [hz] using bound G (max_dominates G h)

theorem balanced (hz : low G = ∅) (hg : Fintype.card V = 2 * gamma G)
    {A : Finset V} (h : maximal G A) : A.card = gamma G := by
  have := max_bound G hz h
  have := max_bound G hz (max_compl G h)
  have := card_compl_add_card A
  omega

theorem strict_across (hz : low G = ∅) (hg : Fintype.card V = 2 * gamma G)
    {A : Finset V} (h : maximal G A) {v : V} (hv : v ∉ A) :
    G.degree v < 2 * cnt G v A := by
  have hb := balanced G hz hg h
  have h1 := flip G hv
  have h2 := cnt_sum G v A
  by_contra! hn
  have hi : maximal G (insert v A) := by
    intro B
    exact (h B).trans (by omega)
  have hh := balanced G hz hg hi
  rw [card_insert_of_notMem hv] at hh
  omega

theorem forced_three (hz : low G = ∅) (hg : Fintype.card V = 2 * gamma G)
    {A : Finset V} (h : maximal G A) {v : V} (hv : v ∈ A)
    (hi : 2 ≤ cnt G v A) :
    ∃ u, u ∉ A ∧ G.Adj u v ∧ G.degree u = 3 ∧ cnt G u A = 2 := by
  by_contra! bad
  have hd : dominates G (A.erase v) := by
    intro u hu
    by_cases e : u = v
    · subst u
      have eq : (A.erase v).filter (G.Adj v) = A.filter (G.Adj v) := by
        ext w
        by_cases he : w = v
        · subst w; simp
        · simp [he]
      simpa only [cnt,eq] using hi
    have hna : u ∉ A := fun ha => hu (mem_erase.mpr ⟨e,ha⟩)
    have hh := strict_across G hz hg h hna
    have h3 := high_only G hz u
    have hrew : cnt G u A = cnt G u (insert v (A.erase v)) := by rw [insert_erase hv]
    unfold cnt at hrew
    rw [filter_insert] at hrew
    unfold cnt at hh ⊢
    by_cases hadj : G.Adj u v
    · rw [ite_eq_left hadj, card_insert_of_notMem (by simp)] at hrew
      have hq := bad u hna hadj
      unfold cnt at hq
      by_cases d : G.degree u = 3
      · have := hq d
        omega
      · omega
    · rw [ite_eq_right hadj] at hrew
      omega
  have ht := bound G hd
  rw [card_erase_of_mem hv] at ht
  have := balanced G hz hg h
  have := card_pos.mpr (show A.Nonempty from ⟨v,hv⟩)
  omega

end WoW389
#print axioms WoW389.tight4
#print axioms WoW389.strict_across
#print axioms WoW389.forced_three
