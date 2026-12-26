import Rise389
import Mathlib.Logic.Equiv.Fintype

/-! Conditional association on a positive slice, via association on each
fixed set of successful coordinates and symmetry of the second event. -/
open Finset
namespace WoW389.Grid
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def shadow (p : ℕ) (A : Finset V) (x : World V) := A.filter fun i => p ≤ (x i).val
def cell (p : ℕ) (A S : Finset V) (f : World V → ℝ) :=
  avg fun x => ind (shadow p A x = S) * f x

omit [Fintype V] [DecidableEq V] in
theorem shadow_inf {p : ℕ} {A : Finset V} {x y : World V}
    (he : shadow p A x = shadow p A y) :
    shadow p A (x ⊓ y) = shadow p A x ∧ shadow p A (x ⊔ y) = shadow p A x := by
  have hs : ∀ i ∈ A, p ≤ (x i).val ↔ p ≤ (y i).val := by
    intro i hi
    have hh := show i ∈ shadow p A x ↔ i ∈ shadow p A y by rw [he]
    simpa only [shadow,mem_filter,hi,true_and] using hh
  constructor
  · ext i
    by_cases hi : i ∈ A
    · change i ∈ A.filter (fun j => p ≤ ((x ⊓ y) j).val) ↔ i ∈ A.filter _
      simp only [mem_filter,hi,true_and,Pi.inf_apply]
      change p ≤ min (x i).val (y i).val ↔ _
      rw [le_min_iff,← hs i hi,and_self]
    · simp [shadow,hi]
  · ext i
    by_cases hi : i ∈ A
    · simp only [shadow,mem_filter,hi,true_and,Pi.sup_apply]
      change p ≤ max (x i).val (y i).val ↔ _
      rw [le_max_iff,← hs i hi,or_self]
    · simp [shadow,hi]

theorem cell_assoc {p : ℕ} {A S : Finset V} {f g : World V → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hm : Monotone f) (hm' : Monotone g) :
    cell p A S f * cell p A S g ≤
      cell p A S (fun x => f x * g x) * cell p A S (fun _ => 1) := by
  let μ : World V → ℝ := fun x => ind (shadow p A x = S)
  have prod : ∀ x y, μ x * μ y ≤ μ (x ⊓ y) * μ (x ⊔ y) := by
    intro x y
    by_cases hx : shadow p A x = S
    · by_cases hy : shadow p A y = S
      · obtain ⟨hi,hs⟩ := shadow_inf (hx.trans hy.symm)
        simp [μ,hi,hs,hx,hy]
      · rw [show μ y = 0 from ind_false _ hy,mul_zero]
        exact mul_nonneg (ind_nn _) (ind_nn _)
    · rw [show μ x = 0 from ind_false _ hx,zero_mul]
      exact mul_nonneg (ind_nn _) (ind_nn _)
  have h := fkg f g μ (fun _ => ind_nn _) hf hg hm hm' prod
  unfold cell avg
  rw [div_mul_div_comm,div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [mul_one]
  rw [mul_comm _ (∑ x, ind (shadow p A x = S))]
  exact h

omit [Fintype V] in
theorem map_cells {A S T : Finset V} (hs : S ⊆ A) (ht : T ⊆ A)
    (he : S.card = T.card) :
    ∃ σ : Equiv.Perm V, (∀ i, σ i ∈ A ↔ i ∈ A) ∧ (∀ i, σ i ∈ T ↔ i ∈ S) := by
  let P := fun v => v ∈ A
  have hh : (Finset.subtype P S).card = (Finset.subtype P T).card := by
    rw [card_subtype,card_subtype,filter_true_of_mem (fun _ h => hs h),
      filter_true_of_mem (fun _ h => ht h),he]
  obtain ⟨e,he'⟩ := Equiv.Perm.exists_map_finset_eq _ _ hh
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun x : A => x.val)
    (fun x : A => (e x).val) Subtype.val_injective (Subtype.val_injective.comp e.injective)
  have mem : ∀ i ∈ A, σ i ∈ A := by
    intro i hi
    rw [hσ ⟨i,hi⟩]
    exact (e ⟨i,hi⟩).property
  have ha : ∀ i, σ i ∈ A ↔ i ∈ A := by
    refine fun i => ⟨fun hi => ?_,mem i⟩
    let j : A := e.symm ⟨σ i,hi⟩
    have hj : σ j.val = σ i := by rw [hσ j]; simp [j]
    exact σ.injective hj ▸ j.property
  refine ⟨σ,ha,?_⟩
  intro i
  by_cases hi : i ∈ A
  · let j : A := ⟨i,hi⟩
    change σ j.val ∈ T ↔ j.val ∈ S
    rw [hσ j,← mem_subtype (p := P),← mem_subtype (p := P),← he']
    rw [mem_map_equiv,Equiv.symm_apply_apply]
  · exact iff_of_false (fun h => hi ((ha i).mp (ht h))) (fun h => hi (hs h))

theorem cell_symm {A S T : Finset V} (hs : S ⊆ A) (ht : T ⊆ A)
    (he : S.card = T.card) (p t : ℕ) (G : ℕ → ℝ) :
    cell p A S (fun x => G (hits t A x)) = cell p A T (fun x => G (hits t A x)) := by
  obtain ⟨σ,ha,hst⟩ := map_cells hs ht he
  let e : Equiv.Perm (World V) := σ.arrowCongr (Equiv.refl _)
  have ev : ∀ (x : World V) i, e x (σ i) = x i := by simp [e,Equiv.arrowCongr_apply]
  have mem : ∀ x i j, σ i ∈ shadow j A (e x) ↔ i ∈ shadow j A x := by
    intro x i j
    simp only [shadow,mem_filter,ev,ha]
  have eq : ∀ x, shadow p A (e x) = T ↔ shadow p A x = S := by
    intro x
    constructor
    · intro h
      ext i
      rw [← mem x i p,h,hst]
    · intro h
      ext i
      obtain ⟨j,rfl⟩ := σ.surjective i
      rw [mem x j p,hst,h]
  have heq : ∀ x, hits t A (e x) = hits t A x := by
    intro x
    have hh : shadow t A (e x) = (shadow t A x).map σ.toEmbedding := by
      ext i
      obtain ⟨j,rfl⟩ := σ.surjective i
      rw [mem x j t]
      simp
    change (shadow t A (e x)).card = (shadow t A x).card
    rw [hh,card_map]
  unfold cell avg
  rw [← Equiv.sum_comp e (fun x => ind (shadow p A x = T) * G (hits t A x))]
  simp_rw [heq,eq]

theorem layer_cells (p : ℕ) (A : Finset V) (f : World V → ℝ) (k : ℕ) :
    layer p A f k = ∑ s ∈ powersetCard k A, cell p A s f := by
  unfold layer cell
  rw [← avg_sum _ (fun s x => ind (shadow p A x = s) * f x)]
  congr 1
  funext x
  have hh : shadow p A x ∈ powersetCard k A ↔ hits p A x = k := by
    rw [mem_powersetCard,and_iff_right (show shadow p A x ⊆ A from filter_subset _ _)]
    rfl
  rw [← sum_mul]
  simp [ind,← hh]

theorem layer_assoc (p t : ℕ) (A : Finset V) {f : World V → ℝ} {G : ℕ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ i, 0 ≤ G i)
    (hm : Monotone f) (hm' : Monotone G) (k : ℕ) :
    layer p A f k * layer p A (fun x => G (hits t A x)) k ≤
      layer p A (fun x => f x * G (hits t A x)) k * mass p A k := by
  unfold mass
  simp only [layer_cells,sum_mul_sum]
  refine sum_le_sum fun s hs => sum_le_sum fun u hu => ?_
  obtain ⟨hs,hsk⟩ := mem_powersetCard.mp hs
  obtain ⟨hu,huk⟩ := mem_powersetCard.mp hu
  rw [cell_symm hu hs (huk.trans hsk.symm) p t G,
    cell_symm hu hs (huk.trans hsk.symm) p t (fun _ => 1)]
  exact cell_assoc hf (fun _ => hg _) hm (hm'.comp (hits_mono _ _))

#print axioms layer_assoc
end
end WoW389.Grid
