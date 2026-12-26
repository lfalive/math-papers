import Multiplicity
namespace StackWindows
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


def steps (K : Finset ℝ) (b : ℝ) : Finset ℝ :=
  K.filter fun x => x+b ∈ K ∧ ∀ t ∈ K, x < t → x+b ≤ t

variable {K : Finset ℝ} {s d : ℝ}

lemma bare_count (K : Finset ℝ) (hd : 0 < d) :
    copies K (d,∅) = (steps K d).card := by
  have iff' (a b : ℝ) :
      (a,b) ∈ endpoints K ∧ shape K (a,b) = (d,∅) ↔ a ∈ steps K d ∧ b=a+d := by
    constructor
    · rintro ⟨he,hs⟩
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp he).1
      obtain ⟨hd',h0⟩ := Prod.mk.inj hs
      change b-a=d at hd'
      have heq : b=a+d := by linarith
      refine ⟨mem_filter.mpr ⟨ha,heq ▸ hb,?_⟩,heq⟩
      intro t ht hat
      by_contra! hn
      have ht' : t-a ∈ inside K a b :=
        mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,hat,heq.symm ▸ hn⟩,rfl⟩
      change inside K a b = ∅ at h0
      simp [h0] at ht'
    rintro ⟨ha,rfl⟩
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp ha
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,show a < a+d by linarith⟩,Prod.ext ?_ ?_⟩
    · change a+d-a=d
      ring
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨ht,h1,h2⟩ := mem_filter.mp ht
    exact h2.not_ge (hc t ht h1)
  unfold copies
  apply card_bij (fun e _ => e.1)
  · rintro ⟨a,b⟩ he
    exact ((iff' a b).mp (mem_filter.mp he)).1
  · rintro ⟨a,b⟩ he ⟨c,t⟩ hg (eq : a=c)
    subst c
    exact Prod.ext rfl (((iff' _ _).mp (mem_filter.mp he)).2.trans
      ((iff' _ _).mp (mem_filter.mp hg)).2.symm)
  intro x hx
  exact ⟨(x,x+d),mem_filter.mpr ((iff' _ _).mpr ⟨hx,rfl⟩),rfl⟩

lemma spaced {w : Word} (hw : w ∈ words K)
    (hmin : ∀ x ∈ K, ∀ y ∈ K, x < y → s ≤ y-x) :
    s ≤ w.1 ∧ ∀ u ∈ w.2, s ≤ u ∧ u+s ≤ w.1 := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hw
  obtain ⟨he,hlt⟩ := mem_filter.mp hab
  obtain ⟨ha,hb⟩ := mem_product.mp he
  refine ⟨hmin _ ha _ hb hlt,?_⟩
  intro u hu
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
  obtain ⟨ht,h1,h2⟩ := mem_filter.mp ht
  exact ⟨hmin _ ha _ ht h1,show t-a+s ≤ b-a by linarith [hmin _ ht _ hb h2]⟩

#print axioms bare_count
#print axioms spaced
end
end StackWindows
