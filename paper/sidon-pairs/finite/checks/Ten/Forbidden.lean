import PairExperiment
import Mathlib.Data.Finset.Union

/- A within-row difference uses one of twenty ordered endpoint choices.
   The remaining blocked values cost eight times the sum of pair scores. -/
noncomputable section

namespace PairTails.Match

open Finset

variable {X : Type*}

def dif (R : Club → X → Bool → ℤ) (e : Edge) (x y : X) (s : Bool × Bool) : ℤ :=
  R e.1 x s.1 - R e.2 y s.2

def hits (W : Finset ℤ) (R : Club → X → Bool → ℤ) (e : Edge) (x y : X) :=
  univ.filter fun s ↦ dif R e x y s ∈ W

def localScore (W : Finset ℤ) (R : Club → X → Bool → ℤ) (e : Edge) (x y : X) : ℝ :=
  ((hits W R e x y).card : ℝ) / 4

theorem range (W : Finset ℤ) (R : Club → X → Bool → ℤ) (e : Edge) (x y : X) :
    0 ≤ localScore W R e x y ∧ localScore W R e x y ≤ 1 := by
  have h : (hits W R e x y).card ≤ 4 :=
    (card_le_univ _).trans (by decide)
  unfold localScore
  have ht : ((hits W R e x y).card : ℝ) ≤ 4 := by exact_mod_cast h
  constructor <;> linarith only [ht,Nat.cast_nonneg (α := ℝ) (hits W R e x y).card]

def both (W : Finset ℤ) (R : Club → X → Bool → ℤ) (x : Club → X) (e : Edge) :=
  (hits W R e (x e.1) (x e.2)).biUnion fun s ↦
    {dif R e (x e.1) (x e.2) s, -dif R e (x e.1) (x e.2) s}

lemma contains (W : Finset ℤ) (R : Club → X → Bool → ℤ) (x : Club → X)
    (e : Edge) (s : Bool × Bool) (h : dif R e (x e.1) (x e.2) s ∈ W) :
    dif R e (x e.1) (x e.2) s ∈ both W R x e ∧
    -dif R e (x e.1) (x e.2) s ∈ both W R x e := by
  have h0 : s ∈ hits W R e (x e.1) (x e.2) := mem_filter.mpr ⟨mem_univ _,h⟩
  constructor
  · exact mem_biUnion.mpr ⟨s,h0,by simp⟩
  · exact mem_biUnion.mpr ⟨s,h0,by simp⟩

def internal (R : Club → X → Bool → ℤ) (x : Club → X) : Finset ℤ :=
  univ.image fun s : Club × Bool ↦ R s.1 (x s.1) s.2 - R s.1 (x s.1) (!s.2)

/-- The candidate map is typically z ↦ 2z-j. It has already been applied
    when passing the set D of distinct forbidden values. -/
theorem restrict (W : Finset ℤ) (hw : ∀ z ∈ W, -z ∈ W)
    (R : Club → X → Bool → ℤ) (x : Club → X)
    (D : Finset ℤ) (hd : D ⊆ W) (hz : 0 ∉ D)
    (hb : ∀ z ∈ D, ∃ i j a b, z = R i (x i) a - R j (x j) b) :
    D ⊆ internal R x ∪ pairs.biUnion (both W R x) := by
  intro z h
  obtain ⟨i,j,a,b,rfl⟩ := hb z h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact mem_union_right _ (mem_biUnion.mpr
      ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij⟩,(contains W R x (i,j) (a,b) (hd h)).1⟩)
  · subst j
    have hn : b = !a := by
      cases a <;> cases b <;> first | rfl | simp at h; contradiction
    subst b
    exact mem_union_left _ (mem_image.mpr ⟨(i,a),mem_univ _,rfl⟩)
  · have hh := hw _ (hd h)
    rw [neg_sub] at hh
    have hs := (contains W R x (j,i) (b,a) hh).2
    simp only [dif,neg_sub] at hs
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨(j,i),mem_filter.mpr ⟨mem_univ _,hij⟩,hs⟩)

theorem budget (W : Finset ℤ) (R : Club → X → Bool → ℤ) (x : Club → X) :
    ((internal R x ∪ pairs.biUnion (both W R x)).card : ℝ) ≤
       20 + 8 * ∑ e ∈ pairs, score (localScore W R) x e := by
  have hi : (internal R x).card ≤ 20 := card_image_le.trans (by decide)
  have he (e : Edge) : (both W R x e).card ≤
      2 * (hits W R e (x e.1) (x e.2)).card := by
    apply card_biUnion_le.trans
    refine le_trans (sum_le_sum (fun _ _ ↦ card_insert_le _ _)) ?_
    simp [mul_comm]
  have h : (internal R x ∪ pairs.biUnion (both W R x)).card ≤
      20 + ∑ e ∈ pairs, 2 * (hits W R e (x e.1) (x e.2)).card := by
    exact (card_union_le _ _).trans (Nat.add_le_add hi (card_biUnion_le.trans
      (sum_le_sum fun e _ ↦ he e)))
  apply le_trans (Nat.cast_le.mpr h)
  rw [Nat.cast_add,Nat.cast_sum,mul_sum]
  refine le_of_eq (congrArg₂ (· + ·) (by norm_num) (sum_congr rfl (fun e _ ↦ ?_)))
  simp only [score,localScore,Nat.cast_mul,Nat.cast_ofNat]
  ring

#print axioms range
#print axioms restrict
#print axioms budget

end PairTails.Match
