import ParallelPairs
namespace StackPencil
open Finset Module
open scoped Classical RealInnerProductSpace
noncomputable section
variable {F : Type*} [Field F] [Algebra F ℝ]
set_option maxHeartbeats 1800000

variable {A K : Finset ℝ} {δ : ℝ} {σ : F →+* ℂ}

/-- Among all nonzero ordered gaps normalized by δ, those different
from ±1 must be larger, first in the complex copy, then in the real one. -/
def LexNear (σ : F →+* ℂ) (K : Finset ℝ) (δ : ℝ) :=
  ∀ u ∈ K, ∀ v ∈ K, u ≠ v → u-v ≠ δ → v-u ≠ δ →
    ∃ g : F, u-v=δ*algebraMap F ℝ g ∧
      (1 < ‖σ g‖ ∨ (1 ≤ ‖σ g‖ ∧ 1 < |algebraMap F ℝ g|))

theorem conjugate_count (ha : 1 < A.card) (hd : δ ≠ 0) (hk : LexNear σ K δ) :
    ∃ r : ℝ, r ≠ 0 ∧ (sums A K r).card+(starts K δ).card=A.card*K.card := by
  obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp ha
  obtain ⟨φ,hφ,_⟩ := Submodule.exists_le_ker_of_notMem
    (show q-p ∉ (⊥ : Submodule F ℝ) from fun h => hne (sub_eq_zero.mp (show q-p=0 from h)).symm)
  let f := σ.toAddMonoidHom.comp φ.toAddMonoidHom
  have hfn : f (q-p) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hφ
  obtain ⟨a,ha,b,hb,hpos,hmax,ht,hu⟩ := diameter f hp hq hfn
  have hd' : b-a ≠ 0 := by
    intro e
    rw [e,map_zero,norm_zero] at hpos
    exact lt_irrefl _ hpos
  let r := (b-a)/δ
  have hr : r*δ=b-a := div_mul_cancel₀ _ hd
  refine ⟨r,div_ne_zero hd' hd,parallel_count ha hb hd' hu _ hr ?_⟩
  intro x hx y hy u hu' v hv huv he
  by_contra! hn
  obtain ⟨g,hg,hbig⟩ := hk u hu' v hv huv hn.1 hn.2
  rw [hg,←mul_assoc,hr,mul_comm] at he
  have he' : f (y-x) = σ g*f (b-a) := by
    change σ (φ (y-x))=σ g*σ (φ (b-a))
    rw [he,←Algebra.smul_def,map_smul,smul_eq_mul,map_mul]
  have hh := hmax x hx y hy
  rw [he',norm_mul] at hh
  rcases hbig with h|⟨h,h'⟩
  · exact (not_lt_of_ge hh) (lt_mul_of_one_lt_left hpos h)
  have eq : ‖f (y-x)‖=‖f (b-a)‖ := by
    rw [he',norm_mul]
    exact le_antisymm hh (le_mul_of_one_le_left hpos.le h)
  have he'' := ht x hx y hy eq
  rw [he,abs_mul] at he''
  exact (not_lt_of_ge he'') (lt_mul_of_one_lt_left (abs_pos.mpr hd') h')

theorem conjugate_grid (ha : A.Nonempty) (hd : δ ≠ 0) (hk : LexNear σ K δ)
    (ho : Odd (starts K δ).card) : HasOdd (A.product K) := by
  by_cases hh : 1 < A.card
  · rcases Nat.even_or_odd (A.product K).card with h|h
    · obtain ⟨r,_,hr⟩ := conjugate_count hh hd hk
      rw [show (A.product K).card = A.card*K.card from card_product _ _,←hr] at h
      refine ⟨r,show Odd (sums A K r).card from ?_⟩
      rw [Nat.even_add] at h
      exact Nat.not_even_iff_odd.mp (fun he => (Nat.not_even_iff_odd.mpr ho) (h.mp he))
    exact distinct_odd h
  obtain ⟨x,hx⟩ := ha
  obtain ⟨u,hu⟩ := card_pos.mp ho.pos
  have he : (A.product K).image (fun p => p.1+(0:ℝ)*p.2) = A := by
    have hn : K.Nonempty := ⟨u,(mem_filter.mp hu).1⟩
    ext; simp; exact fun _ => hn
  refine ⟨0,?_⟩
  rw [he,show A.card=1 by have := card_pos.mpr (show A.Nonempty from ⟨_,hx⟩); omega]
  decide

theorem conjugate_stack (P : Finset Point) (hp : P.Nonempty)
    (hd : δ ≠ 0) (hk : LexNear σ K δ) (ho : Odd (starts K δ).card) :
    ∃ u : Three, u ≠ 0 ∧ Odd ((Set.image (fun p => inner ℝ p u) (prism P K)).ncard) := by
  rw [prism,←coe_image]
  apply lift_to_space _ (a:=1) (b:=0) (Or.inl one_ne_zero)
  rw [flat_prism]
  exact conjugate_grid (hp.image _) hd hk ho

#print axioms conjugate_count
#print axioms conjugate_grid
#print axioms conjugate_stack
end
end StackPencil
