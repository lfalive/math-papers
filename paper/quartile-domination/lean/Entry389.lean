import Bin389
import Tree389

/-! Linearizing the cost of one row in the indicator of its centre. -/
open Finset SimpleGraph
namespace WoW389.Lottery
noncomputable section
open Pri.Arith
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def alpha := 1-I
def diff (k : ℕ) := due 0 k - due 1 k
def mix (p : ℝ) (k : ℕ) := (1-p)*due 0 k + p*due 1 k
def value (p : ℝ) (d : ℕ) := p*alpha + bin p d (mix p)

def entry (v : V) (X : Finset V) :=
  ind (v ∈ X)*alpha + due 0 (cnt G v X) - ind (v ∈ X)*diff (cnt G v X)

def score (L : Lin V) (F : Finset V) (v : V) := L (fun X => entry G v (F ∪ X))

omit [Fintype V] in
theorem entry_eq (v : V) (X : Finset V) :
    entry G v X = alpha * ind (v ∈ X) + due (Tree.mark X v) (cnt G v X) := by
  by_cases hv : v ∈ X <;> simp [entry,Tree.mark,hv,ind,diff]; ring

theorem score_bound {L : Lin V} (hp : Pos L) (hm : mass L = 1) (F : Finset V) :
    (gamma G:ℝ) ≤ ∑ v, score G L F v := by
  have he : ∀ X : Finset V, (gamma G:ℝ) ≤ ∑ v, entry G v (F ∪ X) := by
    intro X
    simp_rw [entry_eq]
    rw [sum_add_distrib,← mul_sum,ind_sum]
    simpa only [show univ.filter (fun v => v ∈ F ∪ X) = F ∪ X by ext; simp,alpha]
      using Tree.tree_bound G (F ∪ X)
  have h := hp.mono (f := fun _ => (gamma G:ℝ))
    (g := fun X => ∑ v, entry G v (F ∪ X)) he
  rw [const,hm,mul_one,sumE L univ (fun v X => entry G v (F ∪ X))] at h
  exact h

theorem count_hits (v : V) (X : Finset V) :
    cnt G v X = hits (G.neighborFinset v) X := by
  unfold cnt hits
  rw [G.neighborFinset_eq_filter]
  congr 1
  ext u
  simp [and_comm]

omit [Fintype V] in
theorem average_mem {p : ℝ} {L : Lin V} {v : V} (h : mom L {v} = p) :
    L (fun X => ind (v ∈ X)) = p := by
  have e : obs {v} = fun X => ind (v ∈ X) := by
    funext X
    exact ind_congr singleton_subset_iff
  rwa [mom,e] at h

theorem score_neutral {p : ℝ} {L : Lin V} {F : Finset V} {v : V}
    (hx : v ∉ F) (hd : Disjoint (G.neighborFinset v) F)
    (h : ∀ U ⊆ insert v (G.neighborFinset v), mom L U = p^U.card) :
    score G L F v = value p (G.degree v) := by
  let A := G.neighborFinset v
  have hz : v ∉ A := by simp [A]
  have he : ∀ X : Finset V, hits A (F ∪ X) = hits A X := by
    intro X
    rw [hits,hits,inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp hd,empty_union]
  have ha : ∀ U ⊆ A, mom L U = p^U.card := fun U hU => h U (hU.trans (subset_insert v _))
  have hi : ∀ U ⊆ A, mom L (insert v U) = p*mom L U := by
    intro U hU
    rw [h _ (insert_subset_insert v hU),ha U hU,
      card_insert_of_notMem (fun hv => hz (hU hv)),pow_succ']
  have hu : mom L {v} = p := by rw [h _ (by simp)]; simp
  have e : ∀ X, entry G v (F ∪ X) =
      ind (v ∈ X)*alpha + due 0 (hits A X) - ind (v ∈ X)*diff (hits A X) := by
    intro X
    rw [entry,count_hits]
    change ind (v ∈ F ∪ X)*alpha + due 0 (hits A _) - ind (v ∈ F ∪ X)*diff (hits A _) = _
    simp [hx,he]
  unfold score
  simp_rw [e]
  rw [sub,add,scale',average_mem hu,indep_on hi (fun X => diff (hits A X))
    (by intro X; rw [hits_stable (Subset.refl A)]),bin_avg ha,bin_avg ha]
  unfold value diff mix A
  rw [card_neighborFinset_eq_degree,bin_sub,bin_mix]
  ring

theorem iid {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) :
    (gamma G:ℝ) ≤ ∑ v, value p (G.degree v) := by
  obtain ⟨L,hl,h⟩ := independent (fun _ : V => p) (fun _ => hp)
  have ha : ∀ U : Finset V, mom L U = p^U.card := fun U => by simp [h]
  have hm : mass L = 1 := by rw [← zero_mom,ha]; simp
  refine (score_bound G hl hm ∅).trans_eq ?_
  exact sum_congr rfl fun v _ => score_neutral G (by simp) (by simp) (fun U _ => ha U)

theorem value_mono {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) : Antitone (value p) := by
  intro d e de
  apply add_le_add_right
  apply bin_anti hp _ de
  intro k l h
  exact add_le_add (mul_le_mul_of_nonneg_left (due_mono (by decide : 0 ≤ 1) h)
    (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left (due_mono (by decide : 1 ≤ 1) h) hp.1)

#print axioms iid
end
end WoW389.Lottery
