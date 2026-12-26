import Depth389

/-! Simultaneous deletion under strong and weak quota constraints. -/
open Finset
namespace WoW389.Pri
noncomputable section

abbrev Tariff := ℕ → ℕ → ℕ → ℝ

def target (I D : ℝ) (h : ℕ) := I - (h-1:ℕ) * D

structure Guarantee (N : ℕ) (I D : ℝ) (J : Tariff) : Prop where
  nn : ∀ j s l, 0 ≤ J j s l
  lower {V : Type} (F : Finset V) (j s l : V → ℕ) (h : ℕ)
      (hp : 1 ≤ h) (hc : h ≤ 3) (hj : ∀ v ∈ F, 1 ≤ j v ∧ j v ≤ h) :
    target I D h - ∑ v ∈ F, J (j v) (s v) (l v) ≤
      ∑ t : Fin N, step N h t.val * ∏ v ∈ F, gain (s v) (l v) (top t)

structure Row (U : Type) where
  strong : Finset U
  weak : Finset U
  j : U → ℕ
  disj : Disjoint strong weak

variable {U V : Type} [DecidableEq U] {N : ℕ}
namespace Row
variable (R : Row U)

def scope := R.strong ∪ R.weak
def s (u : U) := ∑ z ∈ R.strong.erase u, (R.j z + 1)
def l (u : U) := (R.weak.erase u).card
def fee (J : Tariff) := ∑ u ∈ R.scope, J (R.j u) (R.s u) (R.l u)

def Enough (W : Finset U) :=
  1 ≤ (R.strong \ W).card ∨ 2 ≤ (R.weak \ W).card

def Ready (u : U) (t : Fin N) (x : Draw U N) :=
  1 ≤ hits t (R.strong.erase u) x ∨ 2 ≤ hits t (R.weak.erase u) x

instance (u : U) (t : Fin N) (x : Draw U N) : Decidable (R.Ready u t x) := by
  unfold Ready; infer_instance

def SizeOK (H : U → ℕ) := ∀ u ∈ R.scope, 1 ≤ R.j u ∧ R.j u ≤ H u

theorem ready_mono (u : U) (t : Fin N) : Monotone (R.Ready u t) :=
  fun _ _ h => Or.imp (fun a => le_trans a (hits_mono _ _ h))
    (fun a => le_trans a (hits_mono _ _ h))

theorem stable (u : U) (t : Fin N) (x : Draw U N) (z : Fin N) :
    R.Ready u t (Function.update x u z) ↔ R.Ready u t x := by
  simp only [Ready,hits_skip (notMem_erase _ _)]

theorem success [Fintype U] [NeZero N] {H : U → ℕ} (hok : R.SizeOK H)
    (u : U) (t : Fin N) :
    gain (R.s u) (R.l u) (top t) ≤ (depth H N).av (fun x => ind (R.Ready u t x)) := by
  apply av_gain H _ _ _ (fun z => R.j z + 1)
  · exact fun v hv => Nat.succ_le_succ (hok v (mem_union_left _ (mem_erase.mp hv).2)).2
  · intro v hv
    have h := hok v (mem_union_right _ (mem_erase.mp hv).2)
    exact h.1.trans h.2
  · exact R.disj.mono (erase_subset _ _) (erase_subset _ _)

theorem suffice (W : Finset U) (x : Draw U N) (h0 : R.Enough ∅)
    (hw : ∀ u ∈ W, u ∈ R.scope → R.Ready u (x u) x) : R.Enough W := by
  have sub : ∀ A ⊆ R.scope, A \ W ⊆ A := fun _ _ => sdiff_subset
  by_cases he : (W ∩ R.scope).Nonempty
  · obtain ⟨u,hu,hm⟩ := exists_max_image _ x he
    obtain ⟨hw',hr⟩ := mem_inter.mp hu
    have hk : ∀ A ⊆ R.scope, hits (x u) (A.erase u) x ≤ (A \ W).card := by
      intro A hA
      apply card_le_card
      intro v hv
      obtain ⟨ha,hb⟩ := mem_filter.mp hv
      have hv' := (mem_erase.mp ha).2
      exact mem_sdiff.mpr ⟨hv',fun h => hb.not_ge (hm v (mem_inter.mpr ⟨h,hA hv'⟩))⟩
    exact Or.imp (fun a => a.trans (hk _ subset_union_left))
      (fun a => a.trans (hk _ subset_union_right)) (hw u hw' hr)
  · have hx : ∀ A ⊆ R.scope, A \ W = A := by
      intro A hA
      exact Subset.antisymm (sub _ hA) fun v hv => mem_sdiff.mpr
        ⟨hv,fun h => he ⟨v,mem_inter.mpr ⟨h,hA hv⟩⟩⟩
    rw [Enough,hx _ subset_union_left,hx _ subset_union_right]
    simpa [Enough] using h0

end Row

variable (R : V → Row U) (F : Finset V)
def touch (u : U) := F.filter fun v => u ∈ (R v).scope

def Safe (u : U) (x : Draw U N) := ∀ v ∈ touch R F u, (R v).Ready u (x u) x
instance (u : U) (x : Draw U N) : Decidable (Safe R F u x) := by
  unfold Safe; infer_instance

variable {H : U → ℕ} {I D : ℝ} {J : Tariff} {A : Finset U}
def debt (J : Tariff) (u : U) :=
  ∑ v ∈ touch R F u, J ((R v).j u) ((R v).s u) ((R v).l u)

theorem debt_le (A : Finset U) (hJ : ∀ j s l, 0 ≤ J j s l) :
    ∑ u ∈ A, debt R F J u ≤ ∑ v ∈ F, (R v).fee J := by
  simp only [debt,touch,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ => hJ _ _ _)

theorem safe_gain [Fintype U] [NeZero N] (hJ : Guarantee N I D J)
    (hok : ∀ v ∈ F, (R v).SizeOK H) (u : U) (hp : 1 ≤ H u) (hc : H u ≤ 3) :
    target I D (H u) - debt R F J u ≤ (depth H N).av (fun x => ind (Safe R F u x)) := by
  have hj : ∀ v ∈ touch R F u, 1 ≤ (R v).j u ∧ (R v).j u ≤ H u := by
    intro v hv
    obtain ⟨h1,h2⟩ := mem_filter.mp hv
    exact hok v h1 u h2
  let f := fun (t : Fin N) (x : Draw U N) => ind (∀ v ∈ touch R F u, (R v).Ready u t x)
  have he : ∀ t x c, f t (Function.update x u c) = f t x := by
    intro t x c
    apply ind_congr
    simp only [Row.stable]
  change _ ≤ (depth H N).av (fun x => f (x u) x)
  rw [Law.condition _ u f he]
  refine (hJ.lower (touch R F u) (fun v => (R v).j u) (fun v => (R v).s u)
    (fun v => (R v).l u) _ hp hc hj).trans ?_
  refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (step_nn _ _ _)
  refine le_trans ?_ ((depth H N).assoc_many _ (fun v => (R v).Ready u t)
    fun v _ => (R v).ready_mono u t)
  exact prod_le_prod₀ (fun _ _ => gain_nn _ _ (top_mem t).1 (top_mem t).2)
    (fun v hv => (R v).success (hok v (mem_filter.mp hv).1) u t)

theorem schedule [Fintype U] [NeZero N] (hJ : Guarantee N I D J)
    (hok : ∀ v ∈ F, (R v).SizeOK H) (h0 : ∀ v ∈ F, (R v).Enough ∅)
    (hA : ∀ u ∈ A, 1 ≤ H u ∧ H u ≤ 3) :
    ∃ W ⊆ A, (∀ v ∈ F, (R v).Enough W) ∧
      ∑ u ∈ A, target I D (H u) ≤ (W.card : ℝ) + ∑ v ∈ F, (R v).fee J := by
  let W := fun x : Draw U N => A.filter fun u => Safe R F u x
  have e : ∀ x, ((W x).card : ℝ) = ∑ u ∈ A, ind (Safe R F u x) :=
    fun x => (ind_sum A _).symm
  have h : (∑ u ∈ A, target I D (H u)) - ∑ v ∈ F, (R v).fee J ≤
      (depth H N).av (fun x => ((W x).card : ℝ)) := by
    simp_rw [e]
    rw [Law.av_sum _ A (fun u x => ind (Safe R F u x))]
    refine (sub_le_sub_left (debt_le R F A hJ.nn) _).trans ?_
    rw [← sum_sub_distrib]
    exact sum_le_sum fun u hu => safe_gain R F hJ hok u (hA u hu).1 (hA u hu).2
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun x => ((W x).card : ℝ)) univ_nonempty
  refine ⟨W x,filter_subset _ _,?_,?_⟩
  · intro v hv
    apply (R v).suffice _ x (h0 v hv)
    intro u hu hr
    exact (mem_filter.mp hu).2 v (mem_filter.mpr ⟨hv,hr⟩)
  · have h' := (depth H N).av_mono (f := fun y => ((W y).card : ℝ))
      (g := fun _ => ((W x).card : ℝ)) fun y => hx y (mem_univ y)
    rw [Law.av_const] at h'
    exact sub_le_iff_le_add.mp (h.trans h')

#print axioms schedule
end
end WoW389.Pri
