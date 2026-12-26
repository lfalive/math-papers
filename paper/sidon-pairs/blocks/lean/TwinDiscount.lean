import TwinBest
namespace JointGrid.Whole
open Finset JointGrid.Rulers JointGrid.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {ι : Type*}

/-! Each row already reserves its own sum. The diagonal differences are all the same. -/
def reduced (V S : Finset ℕ) (i : ℕ) :=
  let D := lone V (S.erase i) ∪ V.image (fun a => (i+a)/3)
  D ∪ D.image (fun x => i-x) ∪ V.offDiag.image (fun p => (i+p.1-p.2)/2) ∪ {i/2}

theorem fewer_one (V S : Finset ℕ) {i : ℕ} (hi : i ∈ S) :
    (reduced V S i).card + 3*V.card + 1 ≤ initial V.card S.card := by
  let T := S.erase i
  have h : (lone V T).card ≤ (forbidden V).card + T.card + T.card*V.card := by
    unfold lone
    rw [←card_product]
    exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add le_rfl card_image_le)) card_image_le)
  let D := lone V T ∪ V.image (fun a => (i+a)/3)
  have hd : D.card ≤ (lone V T).card + V.card :=
    (card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)
  have h2 : (reduced V S i).card ≤ D.card+D.card+V.offDiag.card+1 := by
    apply (card_union_le _ _).trans
    rw [card_singleton]
    exact Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)) card_image_le)) _
  have h3 : S.card=T.card+1 := (card_erase_add_one hi).symm
  rw [offDiag_card] at h2
  have := guard_exact V
  unfold initial
  rw [h3,add_mul,one_mul]
  have h4 : V.card ≤ V.card * V.card := Nat.le_mul_self _
  omega

theorem reduced_safe {V S : Finset ℕ} {r f : ι → ℕ}
    (hr : ∀ i, r i ∈ S) (hf : ∀ i, f i ≤ r i)
    (hold : ∀ i, ∀ a ∈ V, ∀ b ∈ V, a+b ≠ r i)
    (h : ∀ i, f i ∉ reduced V S (r i)) : Alone V S r f := by
  have h1 (i : ι) (s : Bool) :
      pt r f i s ∉ lone V (S.erase (r i)) ∪ V.image (fun a => (r i+a)/3) := by
    intro ht
    apply h i
    apply mem_union_left
    apply mem_union_left
    cases s
    · exact mem_union_left _ ht
    · exact mem_union_right _ (mem_image.mpr ⟨r i-f i,ht,by have := hf i;omega⟩)
  have hh (i) (s) := single_of (fun t => h1 i s (mem_union_left _ t))
  have hd (i) : f i ≠ r i/2 := by
    intro he
    exact h i (mem_union_right _ (mem_singleton.mpr he))
  have h2 (i) (s) : Single V S (pt r f i s) := by
    refine ⟨(hh i s).pass,?_,?_⟩
    · intro t ht he
      by_cases h' : t=r i
      · have h0 := hd i
        have h'0 := hf i
        cases s <;> simp [pt] at he <;> omega
      exact (hh i s).dbl _ (mem_erase.mpr ⟨h',ht⟩) he
    intro t ht w hw he
    by_cases h' : t=r i
    · have hx := pt_sum (hf i) s
      exact (hh i (!s)).pass.out ((show w = pt r f i (!s) by omega) ▸ hw)
    exact (hh i s).add _ (mem_erase.mpr ⟨h',ht⟩) w hw he
  have h3 (i) (s) (a) (ha : a ∈ V) :
      pt r f i s + pt r f i s ≠ pt r f i (!s) + a := by
    intro he
    have := pt_sum (hf i) s
    exact h1 i s (mem_union_right _ (mem_image.mpr ⟨a,ha,by omega⟩))
  refine ⟨hf,hr,h2,?_⟩
  intro i s
  have ht := pt_sum (hf i) s
  have hn : pt r f i s ≠ pt r f i (!s) :=
    fun he => (h2 i s).dbl _ (hr i) (by omega)
  refine ⟨hn,?_,?_,h3 i s,?_⟩
  · intro a ha b hb he
    exact hold i a ha b hb (he.symm.trans ht)
  · intro a ha b hb he
    have hab : a ≠ b := by omega
    apply h i
    apply mem_union_left
    apply mem_union_right
    cases s
    · exact mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,hab⟩,by simp [pt] at ht he;dsimp;omega⟩
    · exact mem_image.mpr ⟨(b,a),mem_offDiag.mpr ⟨hb,ha,hab.symm⟩,by simp [pt] at ht he;dsimp;omega⟩
  simpa using h3 i (!s)

#print axioms fewer_one
#print axioms reduced_safe
end
end JointGrid.Whole
