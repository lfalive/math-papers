import WordCount
namespace StackWindows
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


def copies (K : Finset ℝ) (w : Word) :=
  ((endpoints K).filter fun e => shape K e = w).card

def words (K : Finset ℝ) := (endpoints K).image (shape K)

def Short (K : Finset ℝ) (d : ℝ) : Prop :=
  ∀ w ∈ words K, w.1 < d → Even (copies K w)

structure Pulse (K : Finset ℝ) (d c : ℝ) : Prop where
  mark : 0 < c ∧ c < d
  prior : Short K d
  bare : Odd (copies K (d,∅))
  through : ∀ w ∈ words K, w.1=d → w.2.Nonempty → Odd (copies K w) → c ∈ w.2

theorem by_word (A K : Finset ℝ) (r : ℝ) :
    A.card*K.card = ((A ×ˢ K).image (project r)).card +
      ∑ w ∈ words K, copies K w * (visible A r w).card := by
  rw [exact_count]
  have hm : ∀ e ∈ endpoints K, shape K e ∈ words K := fun _ h => mem_image_of_mem _ h
  congr 1
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro w _
  rw [show copies K w * (visible A r w).card =
      ∑ _e ∈ (endpoints K).filter (fun e => shape K e=w), (visible A r w).card by
        simp only [sum_const,smul_eq_mul,copies]]
  apply sum_congr rfl
  intro e he
  rw [(mem_filter.mp he).2]

lemma occurs {K : Finset ℝ} {w : Word} (h : Odd (copies K w)) :
    w ∈ words K := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨e,h⟩ := card_pos.mp (show 0 < copies K w by omega)
  exact mem_image.mpr ⟨e,mem_filter.mp h⟩

lemma all_even {I : Type*} {S : Finset I} {f : I → ℕ} (h : ∀ i ∈ S, Even (f i)) :
    Even (∑ i ∈ S, f i) := by
  induction S using Finset.induction with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h _ (mem_insert_of_mem hj)))

#print axioms by_word
#print axioms all_even
end
end StackWindows
