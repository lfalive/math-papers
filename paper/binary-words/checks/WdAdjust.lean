import WdShort

open Finset
namespace BinaryDictionary

def points (M K : ℕ) (A : Finset ℕ) :=
  (circuit M A).card + K*(brief M K ∩ circuit M A).card

def capacity (M K : ℕ) := 2*M + K*(brief M K).card

def patch (A B : Finset ℕ) := (A \ B) ∪ (B \ A)

variable {M K x n : ℕ} {A B : Finset ℕ}

theorem increase (hx : x<2*M) (hn : x∉circuit M A)
    (h1 : circuit M A ⊆ circuit M B) (h2 : ∀ t, tour M A x t ∈ circuit M B) :
    points M K A+K ≤ points M K B := by
  have hc := card_le_card h1
  have hi : brief M K ∩ circuit M A ⊆ brief M K ∩ circuit M B :=
    inter_subset_inter (Subset.refl _) h1
  unfold points
  by_cases h : x∈brief M K
  · have e : (brief M K ∩ circuit M A).card < (brief M K ∩ circuit M B).card := by
      apply card_lt_card
      exact ⟨hi,fun f => hn (mem_inter.mp (f (mem_inter.mpr ⟨h,h2 0⟩))).2⟩
    have := Nat.mul_le_mul_left K e
    rw [Nat.mul_succ] at this
    omega
  · have he : (range K).image (tour M A x) ⊆ circuit M B \ circuit M A := by
      intro y hy
      obtain ⟨t,_,rfl⟩ := mem_image.mp hy
      exact mem_sdiff.mpr ⟨h2 _,fun ht => hn ((stable_tour hx).mp ht)⟩
    have e := card_le_card he
    rw [long_tour hx h] at e
    have := card_sdiff_add_card_eq_card h1
    have := Nat.mul_le_mul_left K (card_le_card hi)
    omega

theorem not_full (hm : 0<M) (hne : circuit M A ≠ range (2*M)) :
    points M K A<capacity M K := by
  have hs := card_lt_card (show circuit M A ⊂ range (2*M) from
    ⟨circuit_sub hm,fun h => hne (Subset.antisymm (circuit_sub hm) h)⟩)
  rw [card_range] at hs
  exact Nat.add_lt_add_of_lt_of_le hs (Nat.mul_le_mul_left _ (card_le_card inter_subset_left))

theorem patch_restore (A B : Finset ℕ) (x : ℕ) :
    patch A (toggle B x) = toggle (patch A B) x := by
  ext y
  by_cases h : y=x
  · subst y
    simp only [toggle,patch]
    by_cases a : x∈A <;> by_cases b : x∈B <;> simp [a,b]
  · simp only [toggle_mem h,patch,mem_union,mem_sdiff]

theorem toggle_size : (toggle A x).card ≤ A.card+1 := by
  unfold toggle
  split
  · exact (card_le_card (erase_subset _ _)).trans (by omega)
  · exact card_insert_le _ _

theorem adjust (hm : 0<M) (ha : A ⊆ range M) (fuel : ℕ)
    (hf : capacity M K ≤ points M K A + K*fuel) :
    ∃ B ⊆ range M, circuit M B=range (2*M) ∧
      ∃ E ⊆ range M, E.card≤fuel ∧ patch B E=A := by
  induction fuel generalizing A with
  | zero =>
    have he : circuit M A=range (2*M) := by
      by_contra h
      have := not_full (K:=K) hm h
      omega
    exact ⟨A,ha,he,∅,empty_subset _,by simp,by simp [patch]⟩
  | succ n ih =>
    by_cases he : circuit M A=range (2*M)
    · exact ⟨A,ha,he,∅,empty_subset _,by simp,by simp [patch]⟩
    obtain ⟨x,hx,y,hy,hn,hc,h1,h2,ho⟩ := find_swap hm he
    obtain ⟨h3,h4⟩ := joined hm hx hy hn hc h1 h2 ho
    have hi := increase (K:=K) hx hn h3 h4
    have ht : x/2<M := by omega
    rw [Nat.mul_succ] at hf
    obtain ⟨B,hb,hf,E,he,hs,hp⟩ := ih (toggle_sub ha ht) (by omega)
    refine ⟨B,hb,hf,toggle E (x/2),toggle_sub he ht,toggle_size.trans (by omega),?_⟩
    rw [patch_restore,hp]
    ext z
    by_cases h : z=x/2
    · subst z
      by_cases h : x/2∈A <;> simp [toggle,h]
    · simp only [toggle_mem h]

end BinaryDictionary

#print axioms BinaryDictionary.increase
#print axioms BinaryDictionary.not_full
#print axioms BinaryDictionary.patch_restore
#print axioms BinaryDictionary.toggle_size
#print axioms BinaryDictionary.adjust
