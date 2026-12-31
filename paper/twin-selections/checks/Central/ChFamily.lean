import ChSign
import Mathlib.Combinatorics.SetFamily.LYM

/-! A column with large entries and short rows has fewer feasible sign sets. -/
open Finset
namespace ChainCount
variable {α : Type} [DecidableEq α] {L : ℕ}

theorem small_sperner {s : Finset α} (F : Finset (Finset α))
    (hs : ∀ B ∈ F, B ⊆ s)
    (ha : ∀ B ∈ F, ∀ C ∈ F, B ⊆ C → B = C) :
    F.card ≤ s.card.choose (s.card/2) := by
  let e : Finset α → Finset s := fun B => B.subtype (· ∈ s)
  have lift (B : Finset α) (hb : B ∈ F) (C : Finset α) (hc : C ∈ F)
      (h : e B ⊆ e C) : B = C := by
    apply ha B hb C hc
    intro i hi
    have hi' : (⟨i,hs _ hb hi⟩ : s) ∈ e B := mem_subtype.mpr hi
    exact mem_subtype.mp (h hi')
  have inj : Set.InjOn e ↑F := fun B hb C hc he => lift _ hb _ hc he.subset
  have anti : IsAntichain (· ⊆ ·) (↑(F.image e) : Set (Finset s)) := by
    intro X hx Y hy hxy h
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hy
    exact hxy (congrArg e (lift B hb C hc h))
  simpa only [card_image_of_injOn inj,Fintype.card_coe] using anti.sperner

def total (u : α → Fin L → ℤ) (s B : Finset α) (z : α → Fin L) : ℤ :=
  ∑ i ∈ s, signed u B i (z i)

def Narrow (u : α → Fin L → ℤ) (H X : ℤ) : Prop :=
  0 ≤ H ∧ 0 ≤ X ∧ (∀ i x, X ≤ u i x) ∧ ∀ i x y, u i x ≤ u i y + H

theorem no_comparable {u : α → Fin L → ℤ} {H X : ℤ} (hu : Narrow u H X)
    {s B C : Finset α} (hc : C ⊆ s) (h : B ⊆ C)
    (hs : s.card * H < 2*X)
    {z w : α → Fin L} (hz : total u s B z = 0) (hw : total u s C w = 0) :
    B = C := by
  obtain ⟨hH,hX,hb,hd⟩ := hu
  by_contra he
  obtain ⟨j,hj,hj'⟩ := exists_of_ssubset (show B ⊂ C from ⟨h,fun hh => he (Subset.antisymm h hh)⟩)
  have le : (∑ i ∈ s, ((if i=j then 2*X else 0)-H)) ≤
      ∑ i ∈ s, (signed u C i (w i) - signed u B i (z i)) := by
    refine sum_le_sum fun i _ => ?_
    have hw' := hb i (w i)
    have hz' := hb i (z i)
    have := hd i (w i) (z i)
    have := hd i (z i) (w i)
    by_cases hi : i = j
    · subst i
      simp only [signed,ite_eq_left hj,ite_eq_right hj',ite_true]
      omega
    · by_cases hi' : i ∈ B
      · simp only [signed,ite_eq_right hi,ite_eq_left hi',ite_eq_left (h hi')]
        omega
      · simp only [signed,ite_eq_right hi,ite_eq_right hi']
        split <;> omega
  unfold total at hz hw
  rw [sum_sub_distrib,sum_ite_eq',ite_eq_left (hc hj),sum_const,nsmul_eq_mul,
    sum_sub_distrib,hz,hw] at le
  omega

variable [Fintype α]

theorem small_sym {u : α → Fin L → ℤ} {H X : ℤ} (hu : Narrow u H X)
    (hi : ∀ i, Function.Injective (u i)) (hl : 0 < L)
    (s : Finset α) (hs : s.card * H < 2*X) :
    sym s u 0 ≤ (s.card.choose (s.card/2):ℤ) * ((L:ℤ)^(Fintype.card α-s.card) * peak s.card L) := by
  classical
  let F := s.powerset.filter (fun B => ∃ z, total u s B z = 0)
  have sub (B) (hb : B ∈ F) : B ⊆ s := mem_powerset.mp (mem_filter.mp hb).1
  have hn := small_sperner F sub (by
    intro B hb C hc h
    obtain ⟨z,hz⟩ := (mem_filter.mp hb).2
    obtain ⟨w,hw⟩ := (mem_filter.mp hc).2
    exact no_comparable hu (sub C hc) h hs hz hw)
  let g := fun B => count s (signed u B) 0
  have he : ∑ B ∈ F, g B = sym s u 0 := by
    apply sum_subset (filter_subset _ _)
    intro B hb hn
    refine sum_eq_zero fun z _ => ite_eq_right ?_
    intro h
    exact hn (mem_filter.mpr ⟨hb,z,h.symm⟩)
  have hg (B) : g B ≤ (L:ℤ)^(Fintype.card α-s.card) * peak s.card L :=
    (count_law (signed_inj hi B) hl s).bound 0
  have hp : 0 ≤ g ∅ := sum_nonneg fun _ _ => by split <;> omega
  rw [← he]
  have hb := F.sum_le_card_nsmul g _ (fun B _ => hg B)
  rw [nsmul_eq_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hn) (hp.trans (hg ∅)))

end ChainCount

#print axioms ChainCount.small_sperner
#print axioms ChainCount.no_comparable
#print axioms ChainCount.small_sym
