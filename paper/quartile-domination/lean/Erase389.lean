import Lottery389

/-! Erasure with a prescribed set of probabilities. -/
open Finset
namespace WoW389.Lottery
noncomputable section
variable {V : Type} [DecidableEq V]

def cut (L : Lin V) (u : V) : Lin V := move L (fun X => X.erase u)

theorem cut_apply (L : Lin V) (u : V) (f : Finset V → ℝ) :
    cut L u f = L (fun X => f (X.erase u)) := rfl

theorem mom_cut (L : Lin V) (u : V) (U : Finset V) :
    mom (cut L u) U = if u ∈ U then 0 else mom L U := by
  unfold mom
  rw [cut_apply]
  by_cases h : u ∈ U
  · have e : (fun X : Finset V => obs U (X.erase u)) = 0 := by
      funext X
      exact ind_false _ (fun h' => notMem_erase _ _ (h' h))
    rw [e,map_zero,ite_eq_left h]
  · rw [ite_eq_right h]
    congr 1
    funext X
    apply ind_congr
    exact ⟨fun e => e.trans (erase_subset _ _),
      fun e z hz => mem_erase.mpr ⟨fun h' => h (h' ▸ hz),e hz⟩⟩

def thin (u : V) (p : ℝ) (L : Lin V) : Lin V := p • L + (1-p) • cut L u

theorem thin_apply (L : Lin V) (u : V) (p : ℝ) (f : Finset V → ℝ) :
    thin u p L f = p * L f + (1-p) * L (fun X => f (X.erase u)) := rfl

theorem Pos.thin {L : Lin V} (h : Pos L) (u : V) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) :
    Pos (Lottery.thin u p L) := by
  intro f hf
  exact add_nonneg (mul_nonneg hp.1 (h f hf))
    (mul_nonneg (sub_nonneg.mpr hp.2) (h _ (fun X => hf (X.erase u))))

theorem mom_thin (L : Lin V) (u : V) (p : ℝ) (U : Finset V) :
    mom (thin u p L) U = (if u ∈ U then p else 1)*mom L U := by
  change p * mom L U + (1-p)*mom (cut L u) U = _
  rw [mom_cut]
  split <;> ring

theorem erasures (A : Finset V) (P : V → ℝ) (hp : ∀ u ∈ A, 0 ≤ P u ∧ P u ≤ 1)
    {L : Lin V} (hl : Pos L) :
    ∃ R : Lin V, Pos R ∧
      (∀ U, mom R U = (∏ u ∈ U ∩ A, P u)*mom L U) ∧
      ∀ f : Finset V → ℝ, (∀ u ∈ A, ∀ X, f X ≤ f (X.erase u)) → L f ≤ R f := by
  induction A using Finset.induction_on with
  | empty => exact ⟨L,hl,fun _ => by simp,fun _ _ => le_rfl⟩
  | @insert u A hu ih =>
    obtain ⟨R,hR,hm,hf⟩ := ih fun v hv => hp v (mem_insert_of_mem hv)
    have ht := hp u (mem_insert_self _ _)
    refine ⟨thin u (P u) R,hR.thin _ ht,?_,?_⟩
    · intro U
      rw [mom_thin,hm]
      by_cases h : u ∈ U
      · have he : U ∩ insert u A = insert u (U ∩ A) := by ext; simp; grind
        rw [he,prod_insert (by simp [hu]),ite_eq_left h,mul_assoc]
      · have he : U ∩ insert u A = U ∩ A := by ext; simp; grind
        rw [he,ite_eq_right h,one_mul]
    · intro f h
      have hx := hf f (fun v hv => h v (mem_insert_of_mem hv))
      have hy := hR.mono (h u (mem_insert_self _ _))
      rw [thin_apply]
      linarith only [hx,mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht.2)]

theorem independent [Fintype V] (P : V → ℝ) (hp : ∀ u, 0 ≤ P u ∧ P u ≤ 1) :
    ∃ L : Lin V, Pos L ∧ ∀ U, mom L U = ∏ u ∈ U, P u := by
  have h : Pos (point (univ : Finset V)) := fun _ hf => hf _
  obtain ⟨L,hl,hm,_⟩ := erasures univ P (fun u _ => hp u) h
  refine ⟨L,hl,fun U => ?_⟩
  rw [hm]
  have e : mom (point univ) U = 1 := ind_true _ (subset_univ _)
  simp [e]

def given (L : Lin V) (u : V) := weight L (fun X => ind (u ∈ X))

theorem given_apply (L : Lin V) (u : V) (f : Finset V → ℝ) :
    given L u f = L (fun X => ind (u ∈ X) * f X) := rfl

theorem mom_given (L : Lin V) (u : V) (U : Finset V) :
    mom (given L u) U = mom L (insert u U) := by
  rw [mom,given_apply,mom]
  congr 1
  funext X
  rw [obs,obs,← ind_mul]
  exact ind_congr insert_subset_iff.symm

theorem Pos.given {L : Lin V} (h : Pos L) (u : V) : Pos (Lottery.given L u) :=
  fun _ hf => h _ (fun X => mul_nonneg (ind_nn _) (hf X))

#print axioms erasures
#print axioms independent
end
end WoW389.Lottery
