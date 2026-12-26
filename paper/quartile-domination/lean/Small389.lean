import Sample389
namespace WoW389
open Finset SimpleGraph

private theorem total24 : ∑ d ∈ range 24, fall 24 8 d = 3105322 := by
  norm_num [sum_range_succ,fall,Nat.choose]

private theorem ways24 : Nat.choose 24 9 = 1307504 := by norm_num [Nat.choose]

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem small (hc : G.Connected) (hn : 2 < Fintype.card V) (hq : quart G ≤ 3) :
    gamma G + 1 ≤ mult G * (quart G + (low G).card) := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have h1 := quart_count G hn
  have h2 := quart_range G hn
  have h3 := twice_gamma G
  have h4 := low_le G hc hn
  have h5 := mult_ge G hc hn
  have hg : ∀ v, 0 < G.degree v := fun v => hc.preconnected.degree_pos_of_nontrivial v
  have hq1 : 1 ≤ quart G := by
    by_contra! h
    have he : (univ.filter fun v => G.degree v ≤ quart G) = ∅ := by
      ext v
      have := hg v
      simp only [mem_filter,mem_univ,notMem_empty,true_and,iff_false]
      omega
    rw [he,card_empty] at h1
    omega
  by_cases he : quart G = 1
  · have hsub : (univ.filter fun v => G.degree v ≤ quart G) ⊆
        (univ.filter fun v => G.degree v = 1) := by
      intro v hv
      have := (mem_filter.mp hv).2
      have := hg v
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    have hr := (h1.trans (card_le_card hsub)).trans (freq_le G 1)
    have hlo : (univ.filter fun v => G.degree v ≤ quart G) ⊆ low G := by
      intro v hv
      have := (mem_filter.mp hv).2
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    have ha := h1.trans (card_le_card hlo)
    have hu : Fintype.card V ≤ 4 * mult G := by omega
    have hz := Nat.mul_le_mul_right (low G).card h5
    rw [he,mul_add,mul_one]
    by_cases hl : (low G).card = 1
    · omega
    · have := Nat.mul_le_mul_left (mult G)
        (show 2 ≤ (low G).card by omega)
      omega
  by_cases hm : 3 ≤ mult G
  · have ha := Nat.mul_le_mul_right (low G).card hm
    by_cases e : quart G = 2
    · rw [e] at h2
      rw [e,mul_add]
      omega
    · have e' : quart G = 3 := by omega
      rw [e'] at h2
      rw [e',mul_add]
      omega
  have hm' : mult G = 2 := by omega
  rw [hm'] at h2 h4 ⊢
  by_cases he2 : quart G = 2
  · rw [he2] at h2
    omega
  have he3 : quart G = 3 := by omega
  rw [he3] at h2
  by_cases he24 : Fintype.card V = 24
  · have h := sample G 8 hc hn
    rw [he24,hm',total24,ways24] at h
    omega
  · omega
end WoW389
#print axioms WoW389.small
