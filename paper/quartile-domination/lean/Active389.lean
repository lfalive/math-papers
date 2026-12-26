import Components389
import Weights389

/-! Eligible component exchanges and the target saving charged to each one. -/
open Finset SimpleGraph
namespace WoW389.Tree
noncomputable section
open Pri Pri.Arith
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (X : Finset V)

def rich := X.filter fun u => 2 ≤ cnt G u X
def weak := Xᶜ.filter fun v => cnt G v X ≤ 1
def rows := rich G X ∪ Xᶜ.filter fun v => 3 ≤ cnt G v X

def active := (parts G X).filter fun C =>
  C.card ≤ 3 ∧ C.card = (branches G X C).card + 1 ∧ C ⊆ rich G X
def ht (C : Finset V) := min C.card 3

def trim (W : Finset (Finset V)) := X.filter fun u => part G X u ∈ W
def patch (W : Finset (Finset V)) := (links G X).filter fun v => host G X v ∈ W
def finalSet (W : Finset (Finset V)) := (X \ trim G X W) ∪ patch G X W ∪ weak G X

theorem height {C : Finset V} (hc : C ∈ active G X) : 1 ≤ ht C ∧ ht C ≤ 3 := by
  have := parts_pos G X (mem_filter.mp hc).1
  unfold ht
  omega

theorem trim_card {W : Finset (Finset V)} (hw : W ⊆ active G X) :
    (trim G X W).card = W.card + (patch G X W).card := by
  unfold trim patch
  rw [← sum_card_fiberwise_eq_card_filter,← sum_card_fiberwise_eq_card_filter]
  have h : ∀ C ∈ W, (X.filter fun v => part G X v = C).card =
      1 + (branches G X C).card := by
    intro C hc
    obtain ⟨h1,_,h2,_⟩ := mem_filter.mp (hw hc)
    have e : (X.filter fun v => part G X v = C) = C := by
      ext v
      rw [mem_filter,← part_eq G X h1]
    rw [e,h2,add_comm]
  rw [sum_congr rfl h,sum_add_distrib]
  simp [branches]

theorem final_card {W : Finset (Finset V)} (hw : W ⊆ active G X) :
    (finalSet G X W).card + W.card ≤ X.card + (weak G X).card := by
  have h1 := card_union_le ((X \ trim G X W) ∪ patch G X W) (weak G X)
  have h2 := card_union_le (X \ trim G X W) (patch G X W)
  have h3 := card_sdiff_add_card_eq_card (show trim G X W ⊆ X from filter_subset _ _)
  have h4 := trim_card G X hw
  unfold finalSet
  omega

theorem incidence (C : Finset V) (hc : C ∈ parts G X) :
    ((rich G X).filter fun x => part G X x = C).card ≤ C.card := by
  apply card_le_card
  intro x hx
  obtain ⟨h,hx'⟩ := mem_filter.mp hx
  exact (part_eq G X hc).mpr ⟨(mem_filter.mp h).1,hx'⟩

theorem targets (C : Finset V) (hc : C ∈ parts G X) :
    (↑((rich G X).filter fun x => part G X x = C).card:ℝ)*I -
        (↑(branches G X C).card:ℝ)*(I+D) ≤
      if C ∈ active G X then target I D (ht C) else 0 := by
  let E := branches G X C
  let Z := (rich G X).filter fun x => part G X x = C
  have hc' : Z.card ≤ C.card := incidence G X C hc
  have he : C.card ≤ E.card+1 := size_le G X hc
  have hm : (Z.card:ℝ) ≤ E.card + 1 := by exact_mod_cast hc'.trans he
  have hi : 0 < I := by norm_num [I,S]
  have hd : 0 < D := by norm_num [D,S]
  change (Z.card:ℝ)*I - (E.card:ℝ)*(I+D) ≤ _
  split
  next ha =>
    obtain ⟨_,hb,hg,_⟩ := mem_filter.mp ha
    rw [target,ht,min_eq_left hb,hg,Nat.add_sub_cancel]
    exact by linarith only [mul_le_mul_of_nonneg_right hm hi.le]
  next ha =>
    by_cases h : Z.card ≤ E.card
    · have hz : (Z.card:ℝ) ≤ E.card := by exact_mod_cast h
      linarith only [mul_le_mul_of_nonneg_right hz hi.le,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) E.card) hd.le]
    have hf : C ⊆ rich G X := by
      have h1 : Z ⊆ C := by
        intro z hz
        obtain ⟨h2,h3⟩ := mem_filter.mp hz
        exact (part_eq G X hc).mpr ⟨(mem_filter.mp h2).1,h3⟩
      rw [← eq_of_subset_of_card_le h1 (by omega)]
      exact filter_subset _ _
    have hh : 3 < C.card := by
      by_contra! h'
      exact ha (mem_filter.mpr ⟨hc,h',show C.card = E.card + 1 by omega,hf⟩)
    have hg : (3:ℝ) ≤ E.card := by exact_mod_cast (show 3 ≤ E.card by omega)
    have hI : I ≤ 3*D := by norm_num [I,D,S]
    linarith only [mul_le_mul_of_nonneg_right hm hi.le,mul_le_mul_of_nonneg_right hg hd.le,hI]

theorem target_sum :
    (↑(rich G X).card:ℝ)*I - (↑(links G X).card:ℝ)*(I+D) ≤
      ∑ C ∈ active G X, target I D (ht C) := by
  have hr : Set.MapsTo (part G X) (rich G X : Set V) (parts G X : Set (Finset V)) :=
    fun _ hx => mem_image_of_mem _ (mem_filter.mp hx).1
  have he : Set.MapsTo (host G X) (links G X : Set V) (parts G X : Set (Finset V)) :=
    fun _ he => host_mem G X he
  have ha : active G X = (parts G X).filter fun C => C ∈ active G X := by
    ext C
    rw [mem_filter]
    exact ⟨fun h => ⟨(mem_filter.mp h).1,h⟩,And.right⟩
  rw [ha,sum_filter,card_eq_sum_card_fiberwise hr,card_eq_sum_card_fiberwise he,
    Nat.cast_sum,Nat.cast_sum,sum_mul,sum_mul,← sum_sub_distrib]
  exact sum_le_sum (targets G X)

#print axioms target_sum
#print axioms final_card
end
end WoW389.Tree
