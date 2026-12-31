import RbPrimeCut

open Finset
namespace RankSpacing

def Enough (n : ℕ) := n ≤ (digits n)^2*((starts (ranks n)).card+digits n)

def Alternating (n a b : ℕ) :=
  ∃ X ⊆ ranks n ∩ Ico a b, (digits n)^2 ≤ X.card ∧ splitBy (ranks n) X

def Distributed (n d s : ℕ) :=
  ∃ Z ⊆ ranks n, Z.card < 2*s ∧ separated d (ranks n \ Z) ∧
    (good n).card ≤ (starts (ranks n)).card+2*Z.card ∧
    ∀ a b, (ranks n ∩ Ico a b).card ≤
      (starts (ranks n ∩ Ico a b)).card + 2*(Z ∩ Ico a b).card

theorem transfer {X r W d : ℕ} {N : Finset ℕ} (h : ∀ n∈N, n≤X)
    (hw : ∀ D ⊆ oddPrimes X, D.card = 2*r → (shifts N D).card ≤ W)
    (hd : 1≤d) (s : ℕ) :
    ∃ B ⊆ N, B.card*s.choose r ≤ ((oddPrimes X).card*d).choose r*W ∧
      ∀ n ∈ N, n∉B → Distributed n d s := by
  obtain ⟨B,hB,he,hg⟩ := line_exception (fun n hn => rank_top (h n hn)) (shift_transfer h hw) hd s
  refine ⟨B,hB,he,?_⟩
  intro n hn hnb
  obtain ⟨Z,hz,h1,h2,h3,h4⟩ := hg n hn hnb
  exact ⟨Z,hz,h1,h2,by rwa [ranks_count] at h3,h4⟩

variable {n s d : ℕ}

theorem symmetric (h : Distributed n d s) :
    ∃ S ⊆ good n, (good n).card < S.card+4*s ∧
      reflected n S = S ∧ separated d (S.image (idx (oddPrimes n))) := by
  obtain ⟨Z,_,hz,he,_⟩ := h
  obtain ⟨S,hs,h1,h2,h3⟩ := clean_both he
  exact ⟨S,hs,by omega,h2,h3⟩

theorem rough (h : Distributed n d s)
    (mass : n ≤ (digits n)^2*((good n).card+digits n-4*s)) : Enough n := by
  obtain ⟨Z,_,hz,_,he,_⟩ := h
  exact mass.trans (Nat.mul_le_mul_left _ (by omega))

theorem alternating (h : Distributed n d s) (a b : ℕ)
    (mass : (digits n)^2+4*s ≤ (ranks n ∩ Ico a b).card) : Alternating n a b := by
  obtain ⟨Z,_,hz,_,_,he⟩ := h
  have := he a b
  have := card_le_card (show Z ∩ Ico a b ⊆ Z from inter_subset_left)
  exact (block_iff _ _ _ _).mpr (by omega)

end RankSpacing

#print axioms RankSpacing.transfer
#print axioms RankSpacing.symmetric
#print axioms RankSpacing.rough
#print axioms RankSpacing.alternating
