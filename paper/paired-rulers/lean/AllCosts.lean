import PairBlock
import TripleBlock
import QuadBlock
namespace JointGrid.Multi
open Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {ι : Type*}
open JointGrid.Rulers

variable {family : Type} [RulerLists family]

def localOld (r : ℕ) (ρ : ι → ℕ) (T : Finset ℕ) (U : Finset ι) : Finset ℕ :=
  T.filter fun u => ∃ n, r ≤ n ∧ u ∈ window n ∧ ∀ i ∈ U, ρ i ∈ window n

def colShift (ρ : ι → ℕ) (i : ι) : ℝ := 2*(ρ i:ℝ)
def keep2 (ρ : ι → ℕ) (T : Finset ℕ) (f : ℕ → ℕ) (U : Finset ι) (x : ι → ℝ) :=
  ∀ i j, i ≠ j → ({i,j} : Finset ι)=U → pair_ok ρ T f i j x

def keep3 (ρ : ι → ℕ) (T : Finset ℕ) (f : ℕ → ℕ) (U : Finset ι) (x : ι → ℝ) :=
  triples U T (fun j => (f j:ℝ)) x ∧
  triples U T (fun j => -(second f j:ℝ)) (x-colShift ρ)

def keep4 (ρ : ι → ℕ) (U : Finset ι) (x : ι → ℝ) :=
  fours U x ∧ fours U (x-colShift ρ)

variable {U : Finset ι}

theorem pay2 (ρ : ι → ℕ) (T : Finset ℕ) (f : ℕ → ℕ) (hu : U.card=2) :
    Pay ((slots T).card • once U) (keep2 ρ T f U) := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hu
  apply (pay_pair hab ρ T f).mono
  intro x hx i j hij h
  have hi : i=a ∨ i=b := by
    have hi : i ∈ ({i,j} : Finset ι) := by simp
    simpa only [h,mem_insert,mem_singleton] using hi
  have hj : j=a ∨ j=b := by
    have hj : j ∈ ({i,j} : Finset ι) := by simp
    simpa only [h,mem_insert,mem_singleton] using hj
  have ht := pair_ok_swap hx
  grind

theorem pay3 (ρ : ι → ℕ) (T : Finset ℕ) (f : ℕ → ℕ) (hu : U.card=3) :
    Pay ((6*(T.card+1)) • once U) (keep3 ρ T f U) := by
  have h1 := three_pay hu T (fun j => (f j:ℝ)) 0
  have h2 := three_pay hu T (fun j => -(second f j:ℝ)) (colShift ρ)
  rw [show 6*(T.card+1)=3*(T.card+1)+3*(T.card+1) by omega]
  unfold keep3
  simpa only [sub_zero] using h1.pack h2

theorem pay4 (ρ : ι → ℕ) (hu : U.card=4) : Pay (6 • once U) (keep4 ρ U) := by
  have h1 := four_pay hu 0
  have h2 := four_pay hu (colShift ρ)
  unfold keep4
  rw [show (6:ℕ)=3+3 by decide]
  simpa only [sub_zero] using h1.pack h2

def groupAt (r : ℕ) (ρ : ι → ℕ) (U : Finset ι) : Prop :=
  ∃ n, r ≤ n ∧ ∀ i ∈ U, ρ i ∈ window n

variable [Fintype ι]
def active (r : ℕ) (ρ : ι → ℕ) (k : ℕ) :=
  (powersetCard k univ).filter (groupAt r ρ)

lemma member {r k n : ℕ} {ρ : ι → ℕ} (hn : r ≤ n) (hk : U.card=k)
    (hm : ∀ i ∈ U, ρ i ∈ window n) : U ∈ active r ρ k :=
  mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ U,hk⟩,n,hn,hm⟩

def load (r : ℕ) (ρ : ι → ℕ) (T : Finset ℕ) : Index ι :=
  let V := localOld r ρ T
  (∑ U ∈ active r ρ 2, (slots (V U)).card • once U) +
  (∑ U ∈ active r ρ 3, (6*((V U).card+1)) • once U) +
  ∑ U ∈ active r ρ 4, 6 • once U

def safe (r : ℕ) (ρ : ι → ℕ) (T : Finset ℕ) (f : ℕ → ℕ) (x : ι → ℝ) :=
  let V := localOld r ρ T
  ((∀ U ∈ active r ρ 2, keep2 ρ (V U) f U x) ∧
    (∀ U ∈ active r ρ 3, keep3 ρ (V U) f U x)) ∧ ∀ U ∈ active r ρ 4, keep4 ρ U x

theorem pay_all (r : ℕ) (ρ : ι → ℕ) (T : Finset ℕ) (f : ℕ → ℕ) :
    Pay (load r ρ T) (safe r ρ T f) := by
  unfold load safe
  dsimp only
  apply Pay.and
  · apply Pay.and
    · apply Pay.all
      intro U h
      exact pay2 _ _ _ (mem_powersetCard.mp (mem_filter.mp h).1).2
    apply Pay.all
    intro U h
    exact pay3 _ _ _ (mem_powersetCard.mp (mem_filter.mp h).1).2
  apply Pay.all
  intro U h
  exact pay4 _ (mem_powersetCard.mp (mem_filter.mp h).1).2

#print axioms pay2
#print axioms pay3
#print axioms pay4
#print axioms pay_all
end
end JointGrid.Multi
