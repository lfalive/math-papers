import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

open Finset

/-! A deterministic final extension for the mixed rows.
Only membership, arithmetic and cardinal bounds are used. -/
set_option maxHeartbeats 1800000
namespace SidonLists.Mixed

def Sidon (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def diff (A : Finset ℤ) : Finset ℤ :=
  A.offDiag.image fun p => p.1 - p.2

theorem diff_card (A : Finset ℤ) :
    (diff A).card ≤ A.card * A.card - A.card := by
  unfold diff
  exact card_image_le.trans (offDiag_card _).le

theorem diff_symm {A : Finset ℤ} {x y : ℤ} (h : x-y ∈ diff A) : y-x ∈ diff A := by
  obtain ⟨⟨p,q⟩, hpq, e⟩ := mem_image.mp h
  obtain ⟨hp,hq,hne⟩ := mem_offDiag.mp hpq
  refine mem_image.mpr ⟨(q,p),mem_offDiag.mpr ⟨hq,hp,Ne.symm hne⟩,?_⟩
  change p-q = x-y at e
  change q-p = y-x
  omega

theorem join {A B : Finset ℤ} {u v : ℤ} (huv : u ≠ v)
    (ra : ∀ a ∈ A, a%3 = u) (rb : ∀ b ∈ B, b%3 = v)
    (ha : Sidon A) (hb : Sidon B)
    (sep : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x-y ∉ diff A) :
    Sidon (A ∪ B) := by
  have pair (a b c d : ℤ) (a0 : a ∈ A) (b0 : b ∈ B)
      (c0 : c ∈ A) (d0 : d ∈ B) (eq : a+b=c+d) : a=c ∧ b=d := by
    by_cases h : b=d
    · omega
    have hne : c≠a := by omega
    have hd : (c,a) ∈ A.offDiag := mem_offDiag.mpr ⟨c0,a0,hne⟩
    exact False.elim (sep b b0 d d0 h (mem_image.mpr ⟨(c,a),hd,by dsimp;omega⟩))
  intro a ha0 b hb0 c hc0 d hd0 eq
  rcases mem_union.mp ha0 with ah|ah <;>
    rcases mem_union.mp hb0 with bh|bh <;>
    rcases mem_union.mp hc0 with ch|ch <;>
    rcases mem_union.mp hd0 with dh|dh
  · exact ha a ah b bh c ch d dh eq
  all_goals first
    | exact hb a ah b bh c ch d dh eq
    | exact Or.inl (pair a b c d ah bh ch dh eq)
    | exact Or.inr (pair a b d c ah bh dh ch (by omega))
    | exact Or.inr (pair b a c d bh ah ch dh (by omega)).symm
    | exact Or.inl (pair b a d c bh ah dh ch (by omega)).symm
    | (first | have h1 := ra a ah | have h1 := rb a ah)
      (first | have h2 := ra b bh | have h2 := rb b bh)
      (first | have h3 := ra c ch | have h3 := rb c ch)
      (first | have h4 := ra d dh | have h4 := rb d dh)
      omega

theorem blue_triple (b x y : ℤ) (hxy : x≠y) (hbx : b≠x) (hby : b≠y)
    (hm : 2*b≠x+y) (hx : 2*x≠b+y) (hy : 2*y≠b+x) :
    Sidon {b,x,y} := by
  unfold Sidon
  simp only [mem_insert,mem_singleton]
  rintro a (rfl|rfl|rfl) c (rfl|rfl|rfl) d (rfl|rfl|rfl) e (rfl|rfl|rfl) <;> omega

theorem separate_triple (A : Finset ℤ) (b x y : ℤ)
    (h : x-y ∉ diff A) (hx : x-b ∉ diff A) (hy : y-b ∉ diff A) :
    ∀ s ∈ ({b,x,y} : Finset ℤ), ∀ t ∈ ({b,x,y} : Finset ℤ), s≠t → s-t ∉ diff A := by
  have h' : y-x ∉ diff A := fun he => h (diff_symm he)
  have hx' : b-x ∉ diff A := fun he => hx (diff_symm he)
  have hy' : b-y ∉ diff A := fun he => hy (diff_symm he)
  simp only [mem_insert,mem_singleton]
  rintro s (rfl|rfl|rfl) t (rfl|rfl|rfl) hne <;> first | assumption | exact False.elim (hne rfl)

theorem add_pair (A V : Finset ℤ) (b t u v : ℤ) (huv : u ≠ v)
    (ha : Sidon A) (ra : ∀ a ∈ A, a%3 = u)
    (rv : ∀ x ∈ V, x%3 = v) (rb : b%3 = v) (hbt : 2*b ≠ t)
    (hf : ∀ x ∈ V, t-x ∈ V) (hn : ∀ x ∈ V, x ≠ t-x)
    (hc : 3*(A.card*A.card-A.card)+4 < V.card) :
    ∃ x ∈ V, ∃ y ∈ V, x+y=t ∧ x ≠ y ∧ b ≠ x ∧ b ≠ y ∧
      Sidon (A ∪ {b,x,y}) ∧ (A ∪ {b,x,y}).card=A.card+3 := by
  let D := diff A
  let U := D.image (fun z => (t+z)/2)
  let X := D.image (fun z => b+z)
  let Y := D.image (fun z => t-b-z)
  let R := ({b,t-b,(t+b)/3,(2*t-b)/3} : Finset ℤ)
  have hr : R.card ≤ 4 := by
    unfold R
    apply le_trans (card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (card_insert_le _ _)
    simp
  have hc' : (U ∪ X ∪ Y ∪ R).card < V.card := by
    have h := card_union_le (U ∪ X ∪ Y) R
    have h1 := card_union_le (U ∪ X) Y
    have h2 := card_union_le U X
    have hu : U.card ≤ D.card := card_image_le
    have hx : X.card ≤ D.card := card_image_le
    have hy : Y.card ≤ D.card := card_image_le
    have hd : D.card ≤ A.card*A.card-A.card := diff_card A
    omega
  obtain ⟨x,hx,hout⟩ := exists_mem_notMem_of_card_lt_card hc'
  simp only [mem_union,not_or] at hout
  obtain ⟨⟨⟨hu,hX⟩,hY⟩,hR⟩ := hout
  simp only [R,mem_insert,mem_singleton,not_or] at hR
  let y := t-x
  have hy : y ∈ V := hf x hx
  have hxy : x ≠ y := hn x hx
  have hsum : x+y = t := by dsimp [y];omega
  have hbx : b ≠ x := by omega
  have hby : b ≠ y := by omega
  have hm : 2*b ≠ x+y := by omega
  have hx' : 2*x ≠ b+y := by omega
  have hy' : 2*y ≠ b+x := by omega
  have ds : x-y ∉ diff A := fun he => hu (mem_image.mpr ⟨x-y,he,by omega⟩)
  have dx : x-b ∉ diff A := fun he => hX (mem_image.mpr ⟨x-b,he,by omega⟩)
  have dy : y-b ∉ diff A := fun he => hY (mem_image.mpr ⟨y-b,he,by omega⟩)
  have rc (c : ℤ) (h : c ∈ ({b,x,y} : Finset ℤ)) : c%3 = v := by
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact rb
    · exact rv _ hx
    · exact rv _ hy
  have dis : Disjoint A ({b,x,y} : Finset ℤ) :=
    disjoint_left.mpr fun _ ha hb => huv ((ra _ ha).symm.trans (rc _ hb))
  refine ⟨x,hx,y,hy,hsum,hxy,hbx,hby,
    join huv ra rc ha (blue_triple b x y hxy hbx hby hm hx' hy')
      (separate_triple A b x y ds dx dy),?_⟩
  rw [card_union_of_disjoint dis]
  simp [hbx,hby,hxy]

theorem last19 (A V : Finset ℤ) (b t u v : ℤ) (huv : u ≠ v)
    (ha : Sidon A) (ra : ∀ a ∈ A, a%3 = u) (hA : A.card = 35)
    (rv : ∀ x ∈ V, x%3 = v) (rb : b%3 = v) (hbt : 2*b ≠ t)
    (hf : ∀ x ∈ V, t-x ∈ V) (hn : ∀ x ∈ V, x ≠ t-x) (hc : 4222 ≤ V.card) :
    ∃ x ∈ V, ∃ y ∈ V, x+y=t ∧ x ≠ y ∧ b ≠ x ∧ b ≠ y ∧
      Sidon (A ∪ {b,x,y}) ∧ (A ∪ {b,x,y}).card=38 := by
  have h := add_pair A V b t u v huv ha ra rv rb hbt hf hn (by rw [hA];omega)
  rwa [hA] at h

#print axioms join
#print axioms add_pair
#print axioms last19

end SidonLists.Mixed
#print axioms SidonLists.Mixed.diff_card
#print axioms SidonLists.Mixed.diff_symm
#print axioms SidonLists.Mixed.blue_triple
#print axioms SidonLists.Mixed.separate_triple
