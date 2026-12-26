import DisjointCuts
namespace FixedTotals
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 1700000
open SimpleGraph
variable {G : SimpleGraph V} {r b : V → ℕ}

def tie (G : SimpleGraph V) (f : V → ℕ) (i j : V) := G.Adj i j ∧ f i = f j
def loose (G : SimpleGraph V) (r b : V → ℕ) (i j : V) :=
  i = j ∨ G.Adj i j ∧ r i ≠ r j ∧ b i ≠ b j
def freeQuota (G : SimpleGraph V) (r b : V → ℕ) (i : V) := r i - row (tie G b) i
def goodTotals (G : SimpleGraph V) (r b : V → ℕ) :=
  ∀ i, r i + b i = row G.Adj i + 1
def sep (G : SimpleGraph V) (r b : V → ℕ) :=
  ∀ ⦃i j⦄, G.Adj i j → r i = r j → b i ≠ b j
def Admissible (G : SimpleGraph V) (r b : V → ℕ) :=
  goodTotals G r b ∧ sep G r b ∧
  (∀ i, row (tie G b) i ≤ r i) ∧ SepCuts (loose G r b) (freeQuota G r b)

def Red (G : SimpleGraph V) (r b : V → ℕ) (R : Mat V) :=
  Paired R ∧ row R = r ∧ (∀ ⦃i j⦄, R i j → i = j ∨ G.Adj i j) ∧
    (∀ ⦃i j⦄, G.Adj i j → R i j → r i ≠ r j) ∧
    (∀ ⦃i j⦄, G.Adj i j → ¬R i j → b i ≠ b j)

omit [Fintype V] in
lemma loose_symm : Paired (loose G r b) := by
  rintro i j (h | ⟨e,h,k⟩)
  · exact .inl h.symm
  · exact .inr ⟨e.symm,h.symm,k.symm⟩

omit [Fintype V] in
lemma tie_symm : Paired (tie G b) :=
  fun _ _ h => ⟨h.1.symm,h.2.symm⟩

lemma row_sum {R D F : Mat V} (h : ∀ i j, R i j ↔ F i j ∨ D i j)
    (hd : ∀ i j, F i j → ¬D i j) (i : V) : row R i = row F i + row D i := by
  have hs : univ.filter (R i) = univ.filter (F i) ∪ univ.filter (D i) := by
    ext j
    simp [h]
  have ht : Disjoint (univ.filter (F i)) (univ.filter (D i)) := by
    rw [Finset.disjoint_left]
    exact fun j h1 h2 => hd i j (mem_filter.mp h1).2 (mem_filter.mp h2).2
  rw [row,row,row,hs,card_union_of_disjoint ht]

theorem red_iff (ht : goodTotals G r b) :
    (∃ R, Red G r b R) ↔ Admissible G r b := by
  let F := tie G b
  let A := loose G r b
  have hs : Paired A := loose_symm
  have hl : ∀ i, A i i := fun _ => .inl rfl
  constructor
  · rintro ⟨R,hR,hr,hg,h1,h2⟩
    have hf : ∀ ⦃i j⦄, F i j → R i j := by
      intro i j h
      by_contra k
      exact h2 h.1 k h.2
    let D : Mat V := fun i j => R i j ∧ ¬F i j
    have he : ∀ i, r i = row F i + row D i := by
      rw [←hr]
      apply row_sum
      · intro i j
        exact ⟨fun h => or_iff_not_imp_left.mpr fun k => ⟨h,k⟩,fun h => h.elim
          (fun h' => hf h') (fun h' => h'.1)⟩
      · exact fun _ _ h k => k.2 h
    have hp : Paired D := fun _ _ h => ⟨hR h.1,fun k => h.2 (tie_symm k)⟩
    have hd : row D = freeQuota G r b := by
      funext i
      change row D i = r i - row F i
      have := he i
      omega
    refine ⟨ht,fun i j h k l => h1 h (hf ⟨h,l⟩) k,fun i => ?_,(exact_factor hs hl).mp
      ⟨D,⟨?_,hd,?_⟩,hp⟩⟩
    · change row F i ≤ r i
      have := he i
      omega
    · intro i j h
      rcases hg h.1 with e|e
      · exact .inl e
      · exact .inr ⟨e,h1 e h.1,fun k => h.2 ⟨e,k⟩⟩
    · have hflip : flip D = D := by
        funext i j
        exact propext ⟨fun h => hp h,fun h => hp h⟩
      change row (flip D) = _
      rw [hflip,hd]
  · rintro ⟨_,h1,h2,hc⟩
    obtain ⟨D,⟨hD,he,_⟩,hp⟩ := (exact_factor hs hl).mpr hc
    let R := fun i j => F i j ∨ D i j
    have hdis : ∀ i j, F i j → ¬D i j := by
      intro i j h k
      exact (hD k).elim h.1.ne (fun t => t.2.2 h.2)
    refine ⟨R,?_,?_,?_,?_,?_⟩
    · rintro i j (h|h)
      · exact .inl (tie_symm h)
      · exact .inr (hp h)
    · funext i
      rw [row_sum (fun i j => (Iff.rfl : R i j ↔ F i j ∨ D i j)) hdis,he]
      exact Nat.add_sub_of_le (h2 i)
    · rintro i j (h|h)
      · exact .inr h.1
      · exact (hD h).imp_right And.left
    · rintro i j e (h|h) k
      · exact h1 e k h.2
      · exact (hD h).elim e.ne (fun t => t.2.1 k)
    · exact fun _ _ e h k => h (.inl ⟨e,k⟩)

#print axioms red_iff
end
end FixedTotals
