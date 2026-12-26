import TwinClean
namespace JointGrid.Whole
open Finset JointGrid.Rulers JointGrid.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {ι : Type*}

def spare (V R : Finset ℕ) := ∀ t ∈ R, ∀ a ∈ V, ∀ b ∈ V, a+b ≠ t

lemma grow {z : ι → ℕ} {I : Finset ι} {V : Finset ℕ}
    (h : Clean V z I) (hv : Sidon V) :
    Sidon (↑(V ∪ I.image z) : Set ℕ) ∧ (V ∪ I.image z).card = V.card + I.card := by
  induction I using Finset.induction generalizing V with
  | empty => simpa using hv
  | @insert i I hi ih =>
    have hp := h.one _ (mem_insert_self i I)
    have hh := ih (h.move hi) (pass_sidon hv hp)
    rw [image_insert,union_insert,card_insert_of_notMem hi]
    rw [insert_union,card_insert_of_notMem hp.out] at hh
    exact ⟨hh.1,by rw [hh.2];omega⟩

variable {V R : Finset ℕ} {r f : ι → ℕ}

def fresh (r f : ι → ℕ) [Fintype ι] := univ.image (point r f)

lemma Guard.grow [Fintype ι] (h : Guard V R r f) (hv : Sidon V) :
    Sidon (↑(V ∪ fresh r f) : Set ℕ) ∧ (V ∪ fresh r f).card = V.card + 2*Fintype.card ι := by
  simpa [fresh,Fintype.card_prod,mul_comm] using Whole.grow h.clean hv

lemma Guard.spare [Fintype ι] (h : Guard V R r f) (hv : spare V R)
    {R' : Finset ℕ} (hr : R' ⊆ R) (he : ∀ i, r i ∉ R') : spare (V ∪ fresh r f) R' := by
  intro t ht a ha b hb
  have ht' := hr ht
  rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
  · exact hv t ht' a ha b hb
  · obtain ⟨p,_,rfl⟩ := mem_image.mp hb
    rw [add_comm]
    exact (h.one p.1 p.2).add t ht' a ha
  · obtain ⟨p,_,rfl⟩ := mem_image.mp ha
    exact (h.one p.1 p.2).add t ht' b hb
  obtain ⟨p,_,rfl⟩ := mem_image.mp ha
  obtain ⟨q,_,rfl⟩ := mem_image.mp hb
  by_cases e : p=q
  · subst q
    exact (h.one p.1 p.2).dbl t ht'
  by_cases g : p.1=q.1
  · rw [h.sum e g]
    exact fun a => he p.1 (a.symm ▸ ht)
  exact h.gap g t ht'

#print axioms Guard.grow
#print axioms Guard.spare
end
end JointGrid.Whole
