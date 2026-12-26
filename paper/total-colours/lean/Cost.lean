import Fans
import FlipSet
namespace ClackyTLIR.Split
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]
set_option maxHeartbeats 2500000


def delta (K O : SimpleGraph V) (w : Finset V) (i : V) : ℤ :=
  if i ∈ w then 0 else (dg O i:ℤ) - dg K i

def gain (K O : SimpleGraph V) (i j : V) : ℤ :=
  (if O.Adj i j then 1 else 0) - if K.Adj i j then 1 else 0

def loss (K O : SimpleGraph V) (w s : Finset V) : ℤ :=
  (∑ i ∈ s, delta K O w i) - ∑ i ∈ s, ∑ j ∈ s, gain K O i j

def Optimal (G : SimpleGraph V) (p : V → ℕ) :=
  ∀ s, 0 ≤ loss (parityBad G p) (parityOptionalHost G p) ∅ s ∧
    (loss (parityBad G p) (parityOptionalHost G p) ∅ s = 0 →
      (∑ i ∈ s, if p i=1 then weight (paritySameGraph G) i else 0) ≤
      ∑ i ∈ s, if p i=0 then weight (paritySameGraph G) i else 0)

theorem optimal_nat (G : SimpleGraph V) {q : V → Bool}
    (hm : Best (paritySameGraph G) q) (hc : Cheap (paritySameGraph G) q) :
    Optimal G (fun i => if q i then 1 else 0) := by
  let p (i : V) := if q i then 1 else 0
  change Optimal G p
  let K := parityBad G p
  let O := parityOptionalHost G p
  let H := paritySameGraph G
  have hp (v w : V) : p v=p w ↔ q v=q w := by
    cases h : q v <;> cases h' : q w <;> simp [p,h,h']
  have hk (v w : V) : K.Adj v w ↔ H.Adj v w ∧ q v=q w := by
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
    rw [hp];tauto
  have ho (v w : V) : O.Adj v w ↔ H.Adj v w ∧ q v ≠ q w := by
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
    rw [ne_eq,hp];tauto
  have gd (i : V) : delta K O ∅ i =
      ((cutNeighbors H q i).card:ℤ) - (sameNeighbors H q i).card := by
    have h1 : K.neighborFinset i = sameNeighbors H q i := by
      ext j;simp only [sameNeighbors,mem_filter,mem_neighborFinset,hk]
    have h2 : O.neighborFinset i = cutNeighbors H q i := by
      ext j;simp only [cutNeighbors,mem_filter,mem_neighborFinset,ho]
    simp only [delta,notMem_empty,ite_false,dg_eq,←card_neighborFinset_eq_degree,h1,h2]
  have gg (i j : V) : gain K O i j = signArc H q i j := by
    simp only [gain,signArc,arc,hk,ho]
  intro s
  have eq : loss K O ∅ s = energy H q s := by simp only [loss,energy,gd,gg]
  change 0 ≤ loss K O ∅ s ∧ (loss K O ∅ s = 0 → _)
  rw [eq]
  obtain ⟨h,h'⟩ := optimal_flip H q s hm hc
  refine ⟨h,fun he => ?_⟩
  have ht (i : V) : p i=1 ↔ q i=true := by simp [p]
  have hf (i : V) : p i=0 ↔ q i=false := by simp [p]
  simpa only [sideCost,ht,hf] using h' he

section
variable {K O : SimpleGraph V} {w s : Finset V} {x : V}

omit [Fintype V] in
lemma gain_symm (K O : SimpleGraph V) (x y : V) :
    gain K O x y = gain K O y x := by
  unfold gain
  rw [show O.Adj x y ↔ O.Adj y x from ⟨.symm,.symm⟩,show K.Adj x y ↔ K.Adj y x from ⟨.symm,.symm⟩]

lemma loss_insert (K O : SimpleGraph V) (w : Finset V) (hx : x ∉ s) :
    loss K O w (insert x s) = loss K O w s + delta K O w x - 2 * ∑ j ∈ s, gain K O x j := by
  have self : gain K O x x = 0 := by simp [gain]
  unfold loss
  rw [sum_insert hx,sum_insert hx,sum_insert hx,self]
  simp_rw [sum_insert hx]
  rw [sum_add_distrib]
  have he : (∑ i ∈ s, gain K O i x) = ∑ i ∈ s, gain K O x i :=
    sum_congr rfl (fun i _ => gain_symm K O i x)
  rw [he]
  ring

lemma loss_bound (w : Finset V) (hx : x ∉ s) (hn : ∀ i ∈ s, ¬ K.Adj x i)
    {t : Finset V} (ht : t ⊆ s) (ho : ∀ i ∈ t, O.Adj x i) :
    loss K O w (insert x s) ≤ loss K O w s + delta K O w x - 2 * (t.card:ℤ) := by
  have he : (∑ i ∈ t, gain K O x i) = (t.card:ℤ) := by
    calc
      _ = ∑ _i ∈ t, (1:ℤ) := sum_congr rfl fun i h => by simp [gain,ho i h,hn i (ht h)]
      _ = _ := by simp
  have h : (t.card:ℤ) ≤ ∑ i ∈ s, gain K O x i := by
    rw [←he];apply sum_le_sum_of_subset_of_nonneg ht
    intro i hi _
    simp only [gain,ite_eq_right (hn i hi),sub_zero]
    split <;> omega
  rw [loss_insert K O w hx]
  omega

lemma loss_charge (hx : x ∈ s) (hn : x ∉ w) :
    loss K O (insert x w) s = loss K O w s - delta K O w x := by
  have he : (∑ i ∈ s.erase x, delta K O (insert x w) i) =
      ∑ i ∈ s.erase x, delta K O w i := by
    apply sum_congr rfl
    intro i hi
    simp [delta,(mem_erase.mp hi).1]
  unfold loss
  rw [←add_sum_erase _ _ hx,←add_sum_erase s (delta K O w) hx,he]
  simp [delta,hn]
  ring

end

#print axioms optimal_nat
#print axioms loss_insert
#print axioms loss_bound
#print axioms loss_charge
end
end ClackyTLIR.Split
