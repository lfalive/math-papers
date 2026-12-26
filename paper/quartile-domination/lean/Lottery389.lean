import Grid389

/-! Linear functionals on subsets and determination by inclusion moments. -/
open Finset
namespace WoW389.Lottery
noncomputable section
variable {V : Type}

abbrev Lin (V : Type) := (Finset V → ℝ) →ₗ[ℝ] ℝ

def Pos (L : Lin V) := ∀ f : Finset V → ℝ, (∀ x, 0 ≤ f x) → 0 ≤ L f
def mass (L : Lin V) := L (fun _ => 1)

def point (x : Finset V) : Lin V where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def move (L : Lin V) (g : Finset V → Finset V) : Lin V where
  toFun f := L (fun x => f (g x))
  map_add' f h := map_add L (fun x => f (g x)) (fun x => h (g x))
  map_smul' c f := map_smul L c (fun x => f (g x))

def weight (L : Lin V) (w : Finset V → ℝ) : Lin V where
  toFun f := L (fun x => w x * f x)
  map_add' f g := by
    simp only [Pi.add_apply,mul_add]
    exact map_add L (fun x => w x * f x) (fun x => w x * g x)
  map_smul' c f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm (w _) c]
    exact map_smul L c (fun x => w x * f x)

section
variable (L : Lin V)
theorem add (f g : Finset V → ℝ) : L (fun x => f x + g x) = L f + L g := map_add L f g
theorem sub (f g : Finset V → ℝ) : L (fun x => f x - g x) = L f - L g := map_sub L f g
theorem scale (c : ℝ) (f : Finset V → ℝ) : L (fun x => c * f x) = c * L f :=
  map_smul L c f
theorem scale' (c : ℝ) (f : Finset V → ℝ) : L (fun x => f x * c) = L f * c := by
  simp_rw [mul_comm _ c]
  exact scale _ _ _
theorem const (c : ℝ) : L (fun _ => c) = c * mass L := by
  simpa only [mul_one,mass] using scale L c (fun _ => 1)
theorem sumE {α : Type} (A : Finset α) (f : α → Finset V → ℝ) :
    L (fun x => ∑ i ∈ A, f i x) = ∑ i ∈ A, L (f i) := by
  rw [← map_sum]
  congr 1
  funext x
  simp
end

theorem Pos.mono {L : Lin V} (h : Pos L) {f g : Finset V → ℝ} (he : ∀ x, f x ≤ g x) :
    L f ≤ L g := sub_nonneg.mp ((sub L g f) ▸ h _ (fun x => sub_nonneg.mpr (he x)))

variable [DecidableEq V]
def obs (U X : Finset V) := ind (U ⊆ X)
def mom (L : Lin V) (U : Finset V) := L (obs U)

theorem zero_mom (L : Lin V) : mom L ∅ = mass L := by simp [mom,mass,show obs (∅:Finset V) = fun _ => (1:ℝ) by ext; simp [obs]]

theorem eq_condition {L P : Lin V} {A : Finset V}
    (h : ∀ U ⊆ A, mom L U = mom P U) {U B : Finset V} (hu : U ⊆ A) (hb : B ⊆ A) :
    L (fun X => ind (U ⊆ X ∧ Disjoint B X)) = P (fun X => ind (U ⊆ X ∧ Disjoint B X)) := by
  induction B using Finset.induction_on generalizing U with
  | empty => simp; exact h U hu
  | @insert b B _ ih =>
    have hA := insert_subset_iff.mp hb
    have e : ∀ X, ind (U ⊆ X ∧ Disjoint (insert b B) X) =
        ind (U ⊆ X ∧ Disjoint B X) - ind (insert b U ⊆ X ∧ Disjoint B X) := by
      intro X
      by_cases hx : b ∈ X <;> simp [disjoint_insert_left,hx,insert_subset_iff,ind]
    simp_rw [e]
    rw [sub,sub,ih hu hA.2,ih (insert_subset hA.1 hu) hA.2]

theorem determined {L P : Lin V} {A : Finset V}
    (h : ∀ U ⊆ A, mom L U = mom P U) (f : Finset V → ℝ) (hf : ∀ X, f (A ∩ X) = f X) :
    L f = P f := by
  have e : f = fun X => ∑ U ∈ A.powerset, f U * ind (U ⊆ X ∧ Disjoint (A \ U) X) := by
    funext X
    rw [sum_eq_single_of_mem (A ∩ X) (mem_powerset.mpr inter_subset_left)]
    · have hd : Disjoint (A \ (A ∩ X)) X := disjoint_left.mpr fun _ hz hx =>
        (mem_sdiff.mp hz).2 (mem_inter.mpr ⟨(mem_sdiff.mp hz).1,hx⟩)
      rw [ind_true _ ⟨inter_subset_right,hd⟩,hf,mul_one]
    · intro U hU hne
      rw [ind_false _ ?_,mul_zero]
      rintro ⟨hu,hd⟩
      apply hne
      refine Subset.antisymm (subset_inter (mem_powerset.mp hU) hu) ?_
      intro z hz
      obtain ⟨ha,hx⟩ := mem_inter.mp hz
      exact Classical.byContradiction fun hn => disjoint_left.mp hd (mem_sdiff.mpr ⟨ha,hn⟩) hx
  rw [e,sumE,sumE]
  exact sum_congr rfl fun U hU => by
    rw [scale,scale,eq_condition h (mem_powerset.mp hU) sdiff_subset]

theorem lin_ext [Fintype V] {L P : Lin V} (h : ∀ U, mom L U = mom P U) : L = P := by
  apply LinearMap.ext
  intro f
  exact determined (A := univ) (fun U _ => h U) _ (by simp)

#print axioms determined
end
end WoW389.Lottery
