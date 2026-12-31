import RbIsolated

open Finset
namespace RankSpacing

def populated (U B : Finset ℕ) (l u : ℕ → ℕ) (t : ℕ) :=
  B.filter fun b => t ≤ (U ∩ Ico (l b) (u b)).card

theorem isolated_moment {n d s : ℕ} (hd : 1≤d) (h : Distributed n d s) :
    ∃ S ⊆ good n, (good n).card < S.card+12*s ∧ reflected n S = S ∧
    let U := S.image (idx (oddPrimes n))
    separated d U ∧ isolated (ranks n) U ∧
    ∀ (B : Finset ℕ) (l u : ℕ → ℕ) (r T t : ℕ),
      (∀ b∈populated U B l u t, passes (ranks n) (l b) (u b) t) ∧
      (∑ b∈B, (U ∩ Ico (l b) (u b)).card) * T.choose r ≤
        (B.card*t+(populated U B l u t).card*T)*T.choose r +
        moment B (fun b => Ico (l b) (u b)) (r+1) n*(r+1) := by
  obtain ⟨S,hs,hsize,hr,hd',hi⟩ := symmetric_isolated hd h
  let U := S.image (idx (oddPrimes n))
  have ha : U ⊆ ranks n := image_mono _ hs
  have he := iso_split ha hi
  refine ⟨S,hs,hsize,hr,hd',hi,?_⟩
  intro B l u r T t
  have hu (b : ℕ) : U ∩ Ico (l b) (u b) ⊆ ranks n ∩ Ico (l b) (u b) :=
    inter_subset_inter ha (Subset.refl _)
  constructor
  · intro b hb
    exact ⟨_,hu b,(mem_filter.mp hb).2,fun x hx y hy =>
      he x (mem_inter.mp hx).1 y (mem_inter.mp hy).1⟩
  exact many_blocks (v:=fun b => (U ∩ Ico (l b) (u b)).card)
    (m:=fun b => (ranks n ∩ Ico (l b) (u b)).card)
    (fun b _ => card_le_card (hu b)) r T t

end RankSpacing

#print axioms RankSpacing.isolated_moment
