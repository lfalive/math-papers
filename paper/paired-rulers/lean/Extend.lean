import BothShadows
namespace JointGrid.Multi
open Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type*}
open JointGrid.Rulers

variable {family : Type} [RulerLists family]

variable {T B : Finset ℕ} {r : ℕ} {f : ℕ → ℕ}

def pos (B : Finset ℕ) (i : B) := i.val

def replace (B : Finset ℕ) (f : ℕ → ℕ) (x : B → ℕ) (j : ℕ) :=
  if h : j ∈ B then x ⟨j,h⟩ else f j

omit [RulerLists family] in
lemma join_axis {g : ℕ → ℕ} {I : Finset ι} {ρ : ι → ℕ} {x : ι → ℕ}
    (ht : Axis f T) (hc : Clean (T.image f) x I) (hg : ∀ i ∈ T, g i=f i)
    (hr : ∀ i, g (ρ i)=x i) : Axis g (T ∪ I.image ρ) := by
  have h' : Clean (T.image g) (g ∘ ρ) I := by
    rwa [image_congr hg,show g ∘ ρ=x from funext hr]
  exact h'.axis (axis_sub ht (Subset.refl _) hg)

theorem extend_given (h : Disjoint T B) (hf : Fits r f T) {x : B → ℕ}
    (hx : ∀ i, x i ∈ residual r T f (pos B i))
    (hs : safe r (pos B) T f (castRow x)) :
    Fits r (replace B f x) (T ∪ B) := by
  let g := replace B f x
  have hg (j) (hj : j ∈ T) : g j=f j := dite_eq_right (disjoint_left.mp h hj)
  have he (i : B) : g (pos B i)=x i := dite_eq_left i.property
  constructor
  · intro i hi
    change eligible i (g i)
    rcases mem_union.mp hi with hi|hi
    · rw [hg _ hi]
      exact hf.1 _ hi
    rw [show g i=x ⟨i,hi⟩ from he ⟨i,hi⟩]
    exact valid (hx ⟨i,hi⟩)
  intro n hn
  let I := univ.filter fun i : B => pos B i ∈ window n
  have hiw : ∀ i ∈ I, pos B i ∈ window n := fun _ hi => (mem_filter.mp hi).2
  obtain ⟨h1,h2⟩ := shadow_both hs hx hn hiw
  have eq : window n ∩ (T ∪ B) = (window n ∩ T) ∪ I.image (pos B) := by
    rw [inter_union_distrib_left]
    congr 1
    ext i
    constructor
    · intro hi
      obtain ⟨hw,hb⟩ := mem_inter.mp hi
      exact mem_image.mpr ⟨⟨i,hb⟩,mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩
    intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_inter.mpr ⟨hiw j hj,j.property⟩
  rw [eq]
  obtain ⟨ht,ht'⟩ := hf.2 n hn
  refine ⟨join_axis ht h1 (fun j hj => hg _ (mem_inter.mp hj).2) he,?_⟩
  change Axis (second g) _
  apply join_axis ht' h2
  · intro j hj
    rw [second,second,hg j (mem_inter.mp hj).2]
  intro i
  rw [second,he]
  rfl

theorem extend (h : Disjoint T B) (hf : Fits r f T)
    (hb : ∀ i, load r (pos B) T i < (residual r T f (pos B i)).card) :
    ∃ g, Fits r g (T ∪ B) ∧ ∀ i ∈ T, g i=f i := by
  obtain ⟨x,hx,hs⟩ := choose_rows _ _ _ _ hb
  exact ⟨_,extend_given h hf hx hs,fun i hi => dite_eq_right (disjoint_left.mp h hi)⟩

#print axioms extend_given
#print axioms extend
end
end JointGrid.Multi
