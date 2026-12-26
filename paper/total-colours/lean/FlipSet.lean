import Tight
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000

variable (H : SimpleGraph V) [DecidableRel H.Adj] (p : V → Bool) (s : Finset V)

def arc (i j : V) : ℤ := if H.Adj i j ∧ p i ≠ p j then 1 else 0
def signArc (i j : V) : ℤ := arc H p i j - if H.Adj i j ∧ p i = p j then 1 else 0
def swapSide (i : V) : Bool := if i ∈ s then !p i else p i
def across (i j : V) : ℤ :=
  if i ∈ s then (if j ∈ s then 0 else signArc H p i j) else 0

lemma arc_count : ((cutPairs H p).card : ℤ) = ∑ i, ∑ j, arc H p i j := by
  classical
  rw [← Fintype.sum_prod_type (fun z : V × V => arc H p z.1 z.2)]
  unfold arc
  rw [←sum_filter]
  simp [cutPairs]

omit [Fintype V] in
lemma arc_balance (i j : V) :
    arc H p i j - arc H (swapSide p s) i j = across H p s i j + across H p s j i := by
  by_cases he : H.Adj i j
  · have hh := he.symm
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> cases hv : p i <;> cases hw : p j <;>
      norm_num [arc,swapSide,across,signArc,he,hh,hi,hj,hv,hw]
  have hh : ¬ H.Adj j i := fun h => he h.symm
  simp [arc,across,signArc,he,hh]

lemma delta_count (i : V) :
    ∑ j, signArc H p i j =
    ((cutNeighbors H p i).card : ℤ) - (sameNeighbors H p i).card := by
  unfold signArc arc
  rw [sum_sub_distrib,←sum_filter,←sum_filter]
  have h1 : univ.filter (fun j => H.Adj i j ∧ p i ≠ p j) = cutNeighbors H p i := by
    ext; simp [cutNeighbors]
  have h2 : univ.filter (fun j => H.Adj i j ∧ p i = p j) = sameNeighbors H p i := by
    ext; simp [sameNeighbors]
  simp [h1,h2]

def energy : ℤ :=
  (∑ i ∈ s, (((cutNeighbors H p i).card : ℤ) - (sameNeighbors H p i).card)) -
  ∑ i ∈ s, ∑ j ∈ s, signArc H p i j

lemma across_sum : ∑ i, ∑ j, across H p s i j = energy H p s := by
  have aux (i : V) : ∑ j, across H p s i j =
      if i ∈ s then (∑ j, signArc H p i j) - ∑ j ∈ s, signArc H p i j else 0 := by
    by_cases hi : i ∈ s
    · have eq (j : V) : across H p s i j = signArc H p i j -
          (if j ∈ s then signArc H p i j else 0) := by
        by_cases hj : j ∈ s <;> simp [across,hi,hj]
      simp only [eq,sum_sub_distrib,←sum_filter,ite_eq_left hi]
      simp
    simp [across,hi]
  simp_rw [aux,delta_count]
  rw [←sum_filter,sum_sub_distrib]
  simp [energy]

theorem flip_balance :
    ((cutPairs H p).card : ℤ) - (cutPairs H (swapSide p s)).card = 2*energy H p s := by
  rw [arc_count,arc_count,←sum_sub_distrib]
  simp_rw [←sum_sub_distrib,arc_balance,sum_add_distrib]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j => across H p s j i),across_sum]
  ring


def sideCost (b : Bool) := ∑ i ∈ s, if p i=b then weight H i else 0

omit [DecidableRel H.Adj] in
lemma mass_collective :
    mass H (swapSide p s) + sideCost H p s true = mass H p + sideCost H p s false := by
  have aux (b : Bool) :
      sideCost H p s b = ∑ i, if i ∈ s then (if p i=b then weight H i else 0) else 0 := by
    rw [←sum_filter]
    simp [sideCost]
  rw [aux,aux]
  unfold mass
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> cases he : p i <;> simp [swapSide,hi,he]

theorem optimal_flip (hm : Best H p) (hc : Cheap H p) :
    0 ≤ energy H p s ∧
      (energy H p s=0 → sideCost H p s true ≤ sideCost H p s false) := by
  have ha := flip_balance H p s
  have hb := hm (swapSide p s)
  refine ⟨by omega,?_⟩
  intro he
  have h := hc (swapSide p s) (by omega)
  have := mass_collective H p s
  omega

/-- If a simulation adds m vertices on both sides, each with weight two,
and increases the loss by at most zero, the simulated constraints follow. -/
theorem simulate_bound (hm : Best H p) (hc : Cheap H p)
    (m a b : ℕ) (L : ℤ)
    (ha : sideCost H p s true = a+2*m) (hb : sideCost H p s false = b+2*m)
    (hL : energy H p s ≤ L) :
    0 ≤ L ∧ (L=0 → a ≤ b) := by
  obtain ⟨h,hh⟩ := optimal_flip H p s hm hc
  omega

#print axioms flip_balance
#print axioms mass_collective
#print axioms optimal_flip
#print axioms simulate_bound
end
end ClackyTLIR.Split
