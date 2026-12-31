import RbTarget

/-! Factorial moments within blocks of ranks. Each block may have
its own family of simultaneous prime hits and its own diameter. -/
open Finset
namespace RankSpacing

theorem subsets_row (A I : Finset ℕ) (r : ℕ) :
    (A ∩ I).card.choose r = ∑ U ∈ I.powersetCard r, if U ⊆ A then 1 else 0 := by
  classical
  have e : (A ∩ I).powersetCard r = (I.powersetCard r).filter fun U => U ⊆ A := by
    ext U
    simp only [mem_powersetCard,mem_filter,subset_inter_iff]
    tauto
  rw [←card_powersetCard,e,card_filter]

variable {N B : Finset ℕ} {I : ℕ → Finset ℕ} {r W X : ℕ}

theorem block_moment (h : ∀ n∈N, n ≤ X) (J : Finset ℕ)
    (hw : ∀ U ⊆ J, U.card = r → (pre X U).card = r → (shifts N (pre X U)).card ≤ W) :
    (∑ n∈N, (ranks n ∩ J).card.choose r) ≤ J.card.choose r * W := by
  classical
  simp_rw [subsets_row]
  rw [sum_comm,←card_powersetCard,←Nat.nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro U hu
  rw [←card_filter]
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
  by_cases he : (N.filter fun n => U ⊆ ranks n).Nonempty
  · obtain ⟨n,hn⟩ := he
    obtain ⟨ha,hb⟩ := mem_filter.mp hn
    apply le_trans _ (hw U hs hc ((pre_hit (h n ha) hb).1.trans hc))
    apply card_le_card
    intro m hm
    obtain ⟨ha,hb⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨ha,fun _ hp => (is_good ((pre_hit (h m ha) hb).2 hp)).2.2.1⟩
  rw [not_nonempty_iff_eq_empty.mp he]
  simp

def moment (B : Finset ℕ) (I : ℕ → Finset ℕ) (r n : ℕ) :=
  ∑ b ∈ B, (ranks n ∩ I b).card.choose r

theorem window_moment {w : ℕ}
    (h : ∀ n∈N, n ≤ X) (hi : ∀ b∈B, (I b).card ≤ w)
    (hw : ∀ b∈B, ∀ U ⊆ I b, U.card = r → (pre X U).card = r →
      (shifts N (pre X U)).card ≤ W) :
    (∑ n∈N, moment B I r n) ≤ B.card * (w.choose r * W) := by
  unfold moment
  rw [sum_comm,←Nat.nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun b hb => (block_moment h _ (hw b hb)).trans
    (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (hi b hb)))

theorem tail_moment (c : ℕ) :
    (N.filter fun n => c ≤ moment B I r n).card * c ≤ ∑ n∈N, moment B I r n := by
  rw [←Nat.nsmul_eq_mul,←sum_const]
  apply le_trans (b:=∑ n ∈ N.filter (fun n => c ≤ moment B I r n), moment B I r n)
  · exact sum_le_sum fun _ hn => (mem_filter.mp hn).2
  exact sum_le_sum_of_subset (filter_subset _ _)

end RankSpacing

#print axioms RankSpacing.subsets_row
#print axioms RankSpacing.block_moment
#print axioms RankSpacing.window_moment
#print axioms RankSpacing.tail_moment
