import Saving
namespace JointGrid.Multi
open Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type*}
open JointGrid.Rulers

variable {family : Type} [RulerLists family]

variable {r : ℕ} {S : Finset ℕ}

def rich (S : Finset ℕ) (h c : ℕ) :=
  S.filter fun a => budget h c < (choices a).card

theorem quantile (ht : Thin r S) (h c : ℕ) (hm : S.card=c+h+1) :
    (rich S h c).card ≤ h := by
  by_contra! he
  obtain ⟨B,hb,hcard⟩ := exists_subset_card_eq (show h+1 ≤ (rich S h c).card from he)
  have hs : B ⊆ S := hb.trans (filter_subset _ _)
  have hT : (S \ B).card=c := by
    rw [card_sdiff_of_subset hs,hcard,hm]
    omega
  obtain ⟨i,hi⟩ := ht B hs (card_pos.mp (by omega))
  have hh := hi.trans (block_size r B (S \ B) i)
  rw [hcard,hT,Nat.add_sub_cancel] at hh
  exact (mem_filter.mp (hb i.property)).2.not_ge hh

def Ranked (S : Finset ℕ) := ∀ h c, S.card=c+h+1 → (rich S h c).card ≤ h

theorem ranked_criterion {P : ℕ → Prop} :
    Global r P ↔ ∀ S : Finset ℕ, InRange r P S → S.Nonempty → Ranked S → Works r S := by
  constructor
  · intro h S hs _ _
    exact finite_criterion.mp h S hs
  intro h
  exact block_criterion.mpr (fun S hs hn ht => h S hs hn (quantile ht))

theorem finite_bound {h c : ℕ} (hm : S.card=c+h+1)
    (hbig : ∀ i ∈ S, budget h c < (choices i).card)
    (hs : ∀ T ⊂ S, Works r T) : Works r S := by
  by_contra hn
  have hthin := critical_thin (show Critical r S from ⟨hn,hs⟩)
  have hh := quantile hthin h c hm
  have he : rich S h c=S := filter_true_of_mem hbig
  rw [he] at hh
  omega

#print axioms quantile
#print axioms ranked_criterion
#print axioms finite_bound
end
end JointGrid.Multi
