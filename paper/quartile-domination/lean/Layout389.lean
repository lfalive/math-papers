import Bucket389
import AnchorSchedule389

/-! A row after collecting the moving groups which it meets. -/
open Finset
namespace WoW389.Anchor
noncomputable section
open Pri Pri.Arith

structure Layout (U : Type) where
  own : Finset U
  double : Finset U
  single : Finset U
  ad : Disjoint own double
  asg : Disjoint own single
  ds : Disjoint double single
  r : ℕ
  g : ℕ

namespace Layout
variable {U : Type} [DecidableEq U] (A : Layout U)
variable {x : U}

def row : Row U where
  j x := if x ∈ A.own then 1+A.r else if x ∈ A.double then 2 else 1
  strong := (A.own ∪ A.double) ∪ (if A.g=0 then ∅ else A.single)
  weak := if A.g=0 then Row.many A.single else ∅
  disj := by
    by_cases h : A.g=0
    · simp only [h,↓reduceIte,union_empty]
      exact (disjoint_union_left.mpr ⟨A.asg,A.ds⟩).mono_right (Row.many_sub _)
    simp [h]

def weakN := if A.g=0 then A.single.card else 0
def strongN := 2*A.own.card + A.r + 3*A.double.card + 2*A.g*A.single.card

def Valid (i k b a : ℕ) :=
  i ≤ 1 ∧ 2 ≤ k ∧ k ≤ 8 ∧ A.own.card=i ∧ A.r ≤ i ∧ a ≤ A.r ∧ A.g=b+A.r ∧
    A.g ≤ 1 ∧ b+a+2*A.double.card+A.single.card=k+1-i

variable {i k b a : ℕ}

theorem double_j (hx : x ∈ A.double) : A.row.j x = 2 := by
  simp [row,hx,disjoint_right.mp A.ad hx]

theorem single_j (hx : x ∈ A.single) : A.row.j x = 1 := by
  simp [row,disjoint_right.mp A.asg hx,disjoint_right.mp A.ds hx]

theorem strong_sum (hv : A.Valid i k b a) :
    ∑ x ∈ A.row.strong, (A.row.j x + 1) = A.strongN := by
  have h1 : ∑ x ∈ A.own, (A.row.j x + 1) = A.own.card*(2+A.r) := by
    rw [sum_congr rfl (g := fun _ => 2+A.r)
      (fun x hx => by simp [row,hx]; omega),sum_const,nsmul_eq_mul,Nat.cast_id]
  have h2 : ∑ x ∈ A.double, (A.row.j x + 1) = A.double.card*3 := by
    rw [sum_congr rfl (g := fun _ => 3) (fun x hx => by rw [A.double_j hx]),
      sum_const,nsmul_eq_mul,Nat.cast_id]
  have h3 : ∑ x ∈ A.single, (A.row.j x + 1) = A.single.card*2 := by
    rw [sum_congr rfl (g := fun _ => 2) (fun x hx => by rw [A.single_j hx]),
      sum_const,nsmul_eq_mul,Nat.cast_id]
  change ∑ x ∈ A.own ∪ A.double ∪ (if A.g=0 then ∅ else A.single),
    (A.row.j x + 1) = A.strongN
  have h4 : A.own.card*A.r=A.r := by
    unfold Valid at hv
    rcases (show A.own.card=0 ∨ A.own.card=1 by omega) with h|h
    · simp [h,show A.r=0 by omega]
    simp [h]
  unfold Valid at hv
  by_cases hg : A.g=0
  · rw [ite_eq_left hg,union_empty,sum_union A.ad,h1,h2,strongN,hg,mul_add,h4]
    omega
  rw [ite_eq_right hg,sum_union (disjoint_union_left.mpr ⟨A.asg,A.ds⟩),sum_union A.ad,
    h1,h2,h3,strongN,show A.g=1 by omega,mul_add,h4]
  omega

theorem weak_size :
    A.row.weak.card = if A.weakN=1 then 0 else A.weakN := by
  by_cases hg : A.g=0 <;> simp [row,weakN,Row.many,hg]
  split <;> simp

theorem reduced (hv : A.Valid i k b a) (hx : x ∈ A.row.strong) :
    A.row.s x = A.strongN-(A.row.j x+1) := by
  have e := A.strong_sum hv
  rw [← add_sum_erase _ _ hx] at e
  unfold Row.s
  omega

theorem attend (hv : A.Valid i k b a) : A.row.Enough ∅ := by
  have hx : A.row.strong.card = A.own.card + A.double.card +
      (if A.g=0 then 0 else A.single.card) := by
    change (A.own ∪ A.double ∪ (if A.g=0 then ∅ else A.single)).card = _
    by_cases hg : A.g=0
    · rw [ite_eq_left hg,ite_eq_left hg,union_empty,card_union_of_disjoint A.ad,add_zero]
    · rw [ite_eq_right hg,ite_eq_right hg,
        card_union_of_disjoint (disjoint_union_left.mpr ⟨A.asg,A.ds⟩),card_union_of_disjoint A.ad]
  simp only [Row.Enough,sdiff_empty,hx,A.weak_size,weakN]
  unfold Valid at hv
  split_ifs <;> omega

theorem categories (hx : x ∈ A.row.scope) :
    x ∈ A.own ∨ x ∈ A.double ∨ x ∈ A.single := by
  by_cases hg : A.g=0
  · simp only [Row.scope,row,hg,↓reduceIte,union_empty,mem_union] at hx
    exact hx.elim (fun h => h.elim Or.inl (Or.inr ∘ Or.inl))
      (fun h => Or.inr (Or.inr (Row.many_sub _ h)))
  · simpa [Row.scope,row,hg,or_assoc] using hx

theorem row_bound (hv : A.Valid i k b a) : Bound A.row := by
  have hn : A.strongN + 2*A.weakN ≤ 19 := by
    unfold Valid at hv
    unfold strongN weakN
    by_cases h : A.g=0
    · rw [ite_eq_left h,h,mul_zero,zero_mul]
      omega
    · rw [ite_eq_right h,show A.g=1 by omega]
      omega
  have hk : A.row.weak.card ≤ A.weakN := by rw [A.weak_size]; split <;> omega
  intro x hx
  by_cases hs : x ∈ A.row.strong
  · rw [A.reduced hv hs]
    have hc : A.row.l x ≤ A.weakN := (card_le_card (erase_subset _ _)).trans hk
    omega
  · have hy : x ∈ A.row.weak := (mem_union.mp hx).resolve_left hs
    rw [Row.s,erase_eq_of_notMem hs,A.strong_sum hv,Row.l,card_erase_of_mem hy]
    have hz : 0 < A.row.weak.card := card_pos.mpr ⟨x,hy⟩
    omega

def ticket (c : U → ℕ) (x : U) := debit (c x) (A.row.s x) (A.row.l x)
def total (c : U → ℕ) := ∑ x ∈ A.row.scope, A.ticket c x
variable {c : U → ℕ}

theorem weak_out (hx : x ∈ A.row.strong) (z s : ℕ) :
    debit z s (A.row.l x) = debit z s A.weakN := by
  rw [Row.l,erase_eq_of_notMem (disjoint_left.mp A.row.disj hx),A.weak_size]
  unfold debit
  split <;> simp_all

theorem own_ticket (hv : A.Valid i k b a) (hx : x ∈ A.own) (c : U → ℕ) :
    A.ticket c x = debit (c x) (A.strongN-(2*i+A.r)) A.weakN := by
  have hs : x ∈ A.row.strong := mem_union_left _ (mem_union_left _ hx)
  have h0 : 0 < A.own.card := card_pos.mpr ⟨x,hx⟩
  unfold Valid at hv
  have hi : i=1 := by omega
  have he : A.row.j x + 1 = 2*i+A.r := by simp [row,hx,hi]; omega
  rw [ticket,A.weak_out hs,A.reduced hv hs,he]

theorem double_ticket (hv : A.Valid i k b a) (hx : x ∈ A.double) (c : U → ℕ) :
    A.ticket c x = debit (c x) (A.strongN-3) A.weakN := by
  have hs : x ∈ A.row.strong := mem_union_left _ (mem_union_right _ hx)
  rw [ticket,A.weak_out hs,A.reduced hv hs,A.double_j hx]

theorem single_ticket (hv : A.Valid i k b a) (hx : x ∈ A.single) (c : U → ℕ)
    (hn : A.weakN ≠ 1) :
    A.ticket c x = debit (c x) (A.strongN-2*A.g) (A.weakN-1) := by
  by_cases hg : A.g=0
  · have hs : x ∈ A.row.weak := by
      simp only [row,hg,↓reduceIte,Row.many]
      have he : A.single.card ≠ 1 := by simpa [weakN,hg] using hn
      rwa [ite_eq_right he]
    rw [ticket,Row.l,card_erase_of_mem hs,A.weak_size,ite_eq_right hn,Row.s,
      erase_eq_of_notMem (disjoint_right.mp A.row.disj hs),A.strong_sum hv,hg,mul_zero,
      Nat.sub_zero]
  · have hs : x ∈ A.row.strong := by simp [row,hg,hx]
    have he : A.g=1 := by unfold Valid at hv; omega
    rw [ticket,A.reduced hv hs,A.single_j hx,A.weak_out hs,he]
    simp [weakN,hg]

theorem componentSum (c : U → ℕ) :
    A.total c = (∑ x ∈ A.own, A.ticket c x) + (∑ x ∈ A.double, A.ticket c x) +
      if A.weakN=1 then 0 else ∑ x ∈ A.single, A.ticket c x := by
  have hd := disjoint_union_left.mpr ⟨A.asg,A.ds⟩
  rw [total]
  by_cases hg : A.g=0
  · have he : A.row.scope = A.own ∪ A.double ∪ Row.many A.single := by simp [Row.scope,row,hg]
    rw [he,sum_union (hd.mono_right (Row.many_sub _)),sum_union A.ad]
    unfold weakN
    rw [ite_eq_left hg]
    unfold Row.many
    split <;> simp
  · have he : A.row.scope = A.own ∪ A.double ∪ A.single := by simp [Row.scope,row,hg]
    rw [he,sum_union hd,sum_union A.ad]
    simp [weakN,hg]

theorem total_bound (hv : A.Valid i k b a) (c bonus : U → ℕ)
    (ho : ∀ x ∈ A.own, c x = label k A.r)
    (hd : ∀ x ∈ A.double, c x = 0)
    (hs : ∀ x ∈ A.single, ∃ h, 2 ≤ h ∧ (c x = 0 ∨ c x = tag h) ∧ inc i k h ≤ bonus x) :
    A.total c + discount k A.r + b * neg i k ≤
      Anchor.b i k + ∑ x ∈ A.single, bonus x := by
  have o : ∑ x ∈ A.own, A.ticket c x =
      if i=1 then debit (label k A.r) (A.strongN-(2*i+A.r)) A.weakN else 0 := by
    rw [sum_congr rfl (g := fun _ =>
      debit (label k A.r) (A.strongN-(2*i+A.r)) A.weakN)
      (fun x h => by rw [A.own_ticket hv h c,ho x h]),sum_const,nsmul_eq_mul,Nat.cast_id]
    unfold Valid at hv
    rcases (show i=0 ∨ i=1 by omega) with he|he <;> simp [hv.2.2.2.1,he]
  have d : ∑ x ∈ A.double, A.ticket c x =
      A.double.card*debit 0 (A.strongN-3) A.weakN := by
    rw [sum_congr rfl (g := fun _ => debit 0 (A.strongN-3) A.weakN)
      (fun x h => by rw [A.double_ticket hv h c,hd x h]),sum_const,nsmul_eq_mul,Nat.cast_id]
  have hslot :
      (if A.weakN=1 then 0 else ∑ x ∈ A.single, A.ticket c x) ≤
        (if A.weakN=1 then 0 else A.single.card * slot i k (A.strongN-2*A.g) (A.weakN-1)) +
          ∑ x ∈ A.single, bonus x := by
    by_cases he : A.weakN=1
    · simp [he]
    rw [ite_eq_right he,ite_eq_right he]
    have hq : ∀ x ∈ A.single, A.ticket c x ≤
        slot i k (A.strongN-2*A.g) (A.weakN-1) + bonus x := by
      intro x hx
      obtain ⟨h,hh,hc,hb⟩ := hs x hx
      rw [A.single_ticket hv hx c he]
      exact (slot_le hh hc).trans (Nat.add_le_add le_rfl hb)
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum hq
  rw [A.componentSum c,o,d]
  obtain ⟨hi,hk,hk',he,hr,ha,hg,hl,hp⟩ := hv
  have hz := profile_ok hi ⟨hk,hk'⟩ hr ha hp
  have eN : A.strongN = 2*i+A.r+3*A.double.card+2*A.g*A.single.card := by rw [strongN,he]
  unfold witnessRow at hz
  simp only [← hg,show ¬2≤A.g by omega,↓reduceIte,← eN,← show A.weakN = (if A.g=0 then A.single.card else 0) from rfl] at hz
  omega

#print axioms total_bound
end Layout
end
end WoW389.Anchor
