import ChFamily

/-! Count both orientations of a signed collision. With odd entries the
support of a collision has positive even size. -/
open Finset
namespace ChainCount
variable {α : Type} [DecidableEq α] {L : ℕ}

def Reads (p : α → ℤ) : Prop :=
  ∀ A B : Finset α, (∑ i ∈ A, p i) = (∑ i ∈ B, p i) → A = B

def hit (u : α → Fin L → ℤ) (z : α → Fin L) (s : Finset α) : ℤ :=
  ∑ B ∈ s.powerset, if total u s B z = 0 then 1 else 0

theorem hit_nonneg (u : α → Fin L → ℤ) (z : α → Fin L) (s : Finset α) :
    0 ≤ hit u z s := by
  unfold hit
  rw [sum_boole]
  omega

theorem sign_union (u : α → Fin L → ℤ) (z : α → Fin L) {B C : Finset α}
    (hd : Disjoint B C) :
    total u (B ∪ C) B z = (∑ i ∈ B, u i (z i)) - ∑ i ∈ C, u i (z i) := by
  rw [total, sum_union hd, sub_eq_add_neg, ←sum_neg_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_)
  · exact ite_eq_left hi
  · exact ite_eq_right (show i ∉ B from fun h => disjoint_left.mp hd h hi)

theorem sign_parity {u : α → Fin L → ℤ} {z : α → Fin L} {s B : Finset α}
    (hu : ∀ i x, u i x % 2 = 1) (hz : total u s B z = 0) :
    s.card % 2 = 0 := by
  have h (t : Finset α) : (total u t B z - t.card) % 2 = 0 := by
    induction t using Finset.induction_on with
    | empty => simp [total]
    | @insert i t hi ih =>
      unfold total at ih ⊢
      rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      have := hu i (z i)
      unfold signed at *
      split <;> omega
  have := h s
  omega

theorem collision {u : α → Fin L → ℤ} (hu : ∀ i x, u i x % 2 = 1) (z : α → Fin L)
    (hz : ¬Reads (fun i => u i (z i))) :
    ∃ s : Finset α, 0 < s.card ∧ s.card % 2 = 0 ∧ 2 ≤ hit u z s := by
  unfold Reads at hz
  push Not at hz
  obtain ⟨A,B,h,he⟩ := hz
  let C := A \ B
  let D := B \ A
  have hd : Disjoint C D := by
    rw [disjoint_left]
    intro i hi hj
    exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
  have hne : C ≠ D := by
    intro e
    apply he
    ext i
    have h' : i ∈ C ↔ i ∈ D := by rw [e]
    simp only [C,D,mem_sdiff] at h'
    tauto
  have eq : (∑ i ∈ C, u i (z i)) = ∑ i ∈ D, u i (z i) := by
    have h1 := sum_sdiff (f:=fun i => u i (z i)) (show A ∩ B ⊆ A from inter_subset_left)
    have h2 := sum_sdiff (f:=fun i => u i (z i)) (show A ∩ B ⊆ B from inter_subset_right)
    rw [show A \ (A ∩ B) = A \ B by ext; simp] at h1
    rw [show B \ (A ∩ B) = B \ A by ext; simp] at h2
    unfold C D
    omega
  have hc : total u (C ∪ D) C z = 0 := by rw [sign_union u z hd,eq,sub_self]
  have hd' : total u (C ∪ D) D z = 0 := by rw [union_comm,sign_union u z hd.symm,eq,sub_self]
  have hs : 0 < (C ∪ D).card := by
    by_contra! h0
    have hp := card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
    simp only [union_eq_empty] at hp
    exact hne (hp.1.trans hp.2.symm)
  refine ⟨C ∪ D, hs, sign_parity hu hc, ?_⟩
  have sub : ({C,D} : Finset (Finset α)) ⊆ (C ∪ D).powerset.filter
      (fun T => total u (C ∪ D) T z = 0) := by
    intro T hT
    rcases mem_insert.mp hT with hT|hT
    · subst T
      exact mem_filter.mpr ⟨mem_powerset.mpr subset_union_left,hc⟩
    · obtain rfl := mem_singleton.mp hT
      exact mem_filter.mpr ⟨mem_powerset.mpr subset_union_right,hd'⟩
  have hsub := card_le_card sub
  rw [card_pair hne] at hsub
  rw [hit,sum_boole]
  omega

variable [Fintype α]

theorem sum_hit (u : α → Fin L → ℤ) (s : Finset α) :
    ∑ z, hit u z s = sym s u 0 := by
  unfold hit sym
  rw [sum_comm]
  exact sum_congr rfl fun B _ => sum_congr rfl fun z _ => by
    simp only [total,eq_comm]

end ChainCount

#print axioms ChainCount.hit_nonneg
#print axioms ChainCount.sign_union
#print axioms ChainCount.sign_parity
#print axioms ChainCount.collision
#print axioms ChainCount.sum_hit
