import Fixed389
import Expense389
open Finset SimpleGraph
namespace WoW389.Fixed
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def toll (k : ℕ) (S : Finset V) (v : V) :=
  (3*k-2) * (if v ∈ zeroRows G S then 1 else 0) +
  (3*k-2*min k (G.degree v)) * (if v ∈ oneRows G S then 1 else 0)

theorem pay (S : Finset V) {k : ℕ} (hk : 0 < k) :
    3*k*gamma G ≤ (3*k-2)*S.card + 2*Fintype.card V +
       3*k*(low G \ S).card + ∑ v, toll G k S v := by
  have h : ∀ v, Batch.bill G k S v = (toll G k S v : ℝ) := by
    intro v
    have he : 2*min k (G.degree v) ≤ 3*k := by omega
    have h2 : 2 ≤ 3*k := by omega
    simp [Batch.bill,toll, ind, Nat.cast_sub he,Nat.cast_sub h2]
  have h2 : 2 ≤ 3*k := by omega
  have t := Batch.cost G S hk
  simp_rw [h] at t
  have z : ((3*k*gamma G : ℕ) : ℝ) ≤
      (((3*k-2)*S.card + 2*Fintype.card V +
       3*k*(low G \ S).card + ∑ v, toll G k S v : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub h2]
    exact t
  exact_mod_cast z

theorem zero_count (v : V) (l : ℕ) :
    ((powersetCard (l+1) univ).filter fun S => v ∈ zeroRows G S).card ≤
      Nat.choose (Fintype.card V - 1 - G.degree v) (l+1) := by
  let N := G.neighborFinset v
  let C := (insert v N)ᶜ
  have hv : v ∉ N := by simp [N]
  have hn : N.card = G.degree v := G.card_neighborFinset_eq_degree v
  have hc : C.card = Fintype.card V - 1 - G.degree v := by
    have e := card_compl_add_card (insert v N)
    rw [card_insert_of_notMem hv,hn] at e
    unfold C
    omega
  have h : ((powersetCard (l+1) univ).filter fun S => v ∈ zeroRows G S) ⊆
      powersetCard (l+1) C := by
    intro S hs
    obtain ⟨h1,h2⟩ := mem_filter.mp hs
    obtain ⟨_,_,hz,hv⟩ := mem_filter.mp h2
    refine mem_powersetCard.mpr ⟨?_,(mem_powersetCard.mp h1).2⟩
    intro u hu
    refine mem_compl.mpr fun he => ?_
    rcases mem_insert.mp he with rfl|he
    · exact hv hu
    have hp : 0 < cnt G v S := card_pos.mpr ⟨u, mem_filter.mpr
       ⟨hu,(G.mem_neighborFinset v u).mp he⟩⟩
    omega
  simpa only [card_powersetCard,hc] using card_le_card h

def fee (n l k d : ℕ) :=
  (3*k-2) * (n-1-d).choose (l+1) +
  (3*k-2*min k d) * (d * (n-1-d).choose l)

theorem high_count (v : V) (l k : ℕ) (hk : 0 < k) (hd : 3 ≤ G.degree v) :
    (∑ S ∈ powersetCard (l+1) univ, toll G k S v) ≤
    fee (Fintype.card V) l k (G.degree v) := by
  let x := 2*min k (G.degree v) - 2
  let y := 3*k-2*min k (G.degree v)
  have he : x+y=3*k-2 := by unfold x y; omega
  have e : ∀ S, toll G k S v =
      x*(if v ∈ zeroRows G S then 1 else 0) + y*(if badAt G S v then 1 else 0) := by
    intro S
    unfold toll
    by_cases hs : v ∈ S
    · simp [zeroRows,oneRows,badAt,hs]
    rcases Nat.lt_trichotomy (cnt G v S) 1 with h|h|h
    · have hz : cnt G v S = 0 := by omega
      simp [zeroRows,oneRows,badAt,hs,hz,hd,he]
    · simp [zeroRows,oneRows,badAt,hs,h,hd,y]
    · simp [zeroRows,oneRows,badAt,hs,show cnt G v S ≠ 0 by omega,
        show cnt G v S ≠ 1 by omega,show ¬cnt G v S < 2 by omega]
  simp_rw [e]
  rw [sum_add_distrib,← mul_sum,← mul_sum,← card_filter,← card_filter]
  have b := bad_count G v l (by omega)
  rw [fall,ite_eq_right (by omega : G.degree v ≠ 0)] at b
  refine (Nat.add_le_add (Nat.mul_le_mul_left x (zero_count G v l))
    (Nat.mul_le_mul_left y b)).trans ?_
  rw [mul_add,← add_assoc,← add_mul,he]
  exact le_rfl

end WoW389.Fixed
#print axioms WoW389.Fixed.high_count
