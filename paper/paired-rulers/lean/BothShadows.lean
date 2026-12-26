import Shadow
namespace JointGrid.Multi
open Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type*}
open JointGrid.Rulers

variable {family : Type} [RulerLists family]

def castRow (x : ι → ℕ) (i : ι) : ℝ := x i
def other (ρ x : ι → ℕ) (i : ι) : ℕ := 2*ρ i - x i

variable [Fintype ι] {r n : ℕ} {I : Finset ι} {T : Finset ℕ} {ρ : ι → ℕ}
    {f : ℕ → ℕ} {x : ι → ℕ}

lemma paired (hs : safe r ρ T f (castRow x))
    (hx : ∀ i, x i ∈ residual r T f (ρ i)) {U : Finset ι} (hu : U ∈ active r ρ 2)
    {i j : ι} (hne : i ≠ j) (he : ({i,j} : Finset ι)=U) :
    Unblocked ((localOld r ρ T U).image f) (x i) (x j) ∧
    Unblocked ((localOld r ρ T U).image (second f)) (other ρ x i) (other ρ x j) :=
  hs.1.1 U hu i j hne he _ _ rfl rfl (valid (hx i)).1 (valid (hx j)).1

theorem shadow_both (hs : safe r ρ T f (castRow x))
    (hx : ∀ i, x i ∈ residual r T f (ρ i))
    (hn : r ≤ n) (hiw : ∀ i ∈ I, ρ i ∈ window n) :
    Clean ((window n ∩ T).image f) x I ∧
    Clean ((window n ∩ T).image (second f)) (other ρ x) I := by
  have hf (i) (hi : i ∈ I) := (mem_filter.mp (hx i)).2 n hn (hiw i hi)
  constructor
  · exact shadow hn hiw f x (castRow x) (fun j => (f j:ℝ)) 1
      (by intro i;simp [castRow]) (by simp)
      (fun i hi => (hf i hi).1)
      (fun _ hu _ _ hne he => (paired hs hx hu hne he).1)
      (fun _ hu => (hs.1.2 _ hu).1) (fun _ hu => (hs.2 _ hu).1)
  refine shadow hn hiw (second f) (other ρ x) (castRow x-colShift ρ)
    (fun j => -(second f j:ℝ)) (-1) ?_ (by simp)
    (fun i hi => (hf i hi).2)
    (fun _ hu _ _ hne he => (paired hs hx hu hne he).2)
    (fun _ hu => (hs.1.2 _ hu).2) (fun _ hu => (hs.2 _ hu).2)
  intro i
  simp only [Pi.sub_apply,castRow,colShift,other,Nat.cast_sub (valid (hx i)).1.le]
  push_cast
  ring

theorem choose_rows (r : ℕ) (ρ : ι → ℕ) (T : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ i, load r ρ T i < (residual r T f (ρ i)).card) :
    ∃ x : ι → ℕ, (∀ i, x i ∈ residual r T f (ρ i)) ∧ safe r ρ T f (castRow x) := by
  let S (i : ι) := (residual r T f (ρ i)).image fun a : ℕ => (a:ℝ)
  have hb (i : ι) : load r ρ T i < (S i).card := by
    unfold S
    rw [card_image_of_injective _ (Nat.cast_injective (R:=ℝ))]
    exact h i
  obtain ⟨y,hy,hs⟩ := (pay_all r ρ T f).select S hb
  choose x hx he using fun i => mem_image.mp (hy i)
  exact ⟨x,hx,(show castRow x=y from funext he).symm ▸ hs⟩

#print axioms shadow_both
#print axioms choose_rows
end
end JointGrid.Multi
