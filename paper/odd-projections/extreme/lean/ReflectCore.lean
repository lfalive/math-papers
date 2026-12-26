import OppositeTilts

/-! Even cardinality for each reflected pair except at a contact
    with the unpaired part of the bottom layer. -/
namespace OppositeTilts
open Finset
open scoped Classical
noncomputable section

lemma mirrorCard (A B : Finset ℝ) (h : ∀ x, x ∈ A ↔ -x ∈ B) :
    A.card = B.card := by
  have e : A.image Neg.neg = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (h y).mp hy
    · intro hx
      exact mem_image.mpr ⟨-x,(h _).mpr (by simpa),neg_neg _⟩
  exact (card_image_of_injective A neg_injective).symm.trans (congrArg card e)

lemma mirrorOdd (A : Finset ℝ) (hz : 0 ∈ A) (h : ∀ x, x ∈ A ↔ -x ∈ A) :
    Odd A.card := by
  let L := A.filter (· < 0)
  let R := A.filter (0 < ·)
  have eq : L.card = R.card := by
    refine mirrorCard _ _ fun x => ?_
    simp only [L,R,mem_filter]
    exact and_congr (h x) (by constructor <;> intro <;> linarith)
  have left : Disjoint L R := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact (mem_filter.mp hx).2.not_ge (mem_filter.mp hy).2.le
  have ne : 0 ∉ L ∪ R := by simp [L,R]
  have cover : A = insert 0 (L ∪ R) := by
    ext x
    rw [mem_insert,mem_union]
    constructor
    · intro hx
      rcases lt_trichotomy x 0 with h1|h1|h1
      · exact Or.inr (Or.inl (mem_filter.mpr ⟨hx,h1⟩))
      · exact Or.inl h1
      · exact Or.inr (Or.inr (mem_filter.mpr ⟨hx,h1⟩))
    rintro (rfl|hx|hx)
    · exact hz
    · exact (mem_filter.mp hx).1
    · exact (mem_filter.mp hx).1
  exact ⟨L.card,by rw [cover,card_insert_of_notMem ne,card_union_of_disjoint left];omega⟩

def atTilt (S : Finset (ℝ × ℝ)) (t : ℝ) : Finset ℝ :=
  S.image (fun q => q.1 + t*q.2)

/-- Every point in the upper layers has its horizontal reflection. -/
def Balanced (S : Finset (ℝ × ℝ)) :=
  ∀ q ∈ S, (-q.1,q.2) ∈ S

lemma reflects {S : Finset (ℝ × ℝ)} (h : Balanced S) (t y : ℝ) :
    y ∈ atTilt S t ↔ -y ∈ atTilt S (-t) := by
  constructor
  · intro hy
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨(-q.1,q.2),h q hq,by simp; linarith⟩
  · intro hy
    obtain ⟨q,hq,e⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨(-q.1,q.2),h q hq,by dsimp at e ⊢; linarith⟩

theorem reach (S : Finset (ℝ × ℝ)) (hs : S.Nonempty)
    (hp : ∀ q ∈ S, 0 < q.2) (M : ℝ) :
    ∃ t, M ∈ atTilt S t ∧ ∀ y ∈ atTilt S t, M ≤ y := by
  let f := fun q : ℝ × ℝ => (M-q.1)/q.2
  obtain ⟨p,hm,h⟩ := S.exists_max_image f hs
  refine ⟨f p,mem_image.mpr ⟨p,hm,?_⟩,?_⟩
  · dsimp [f]
    rw [div_mul_cancel₀ _ (hp p hm).ne']
    linarith
  intro y hy
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  have hu := (div_le_iff₀ (hp q hq)).mp (h q hq)
  linarith

end
end OppositeTilts
