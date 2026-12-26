import Mathlib.Data.Nat.Dist
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Choose
open Finset
open scoped Classical
noncomputable section
namespace JointGrid.Rulers

def Sidon (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → a=c ∨ a=d

def forbidden (S : Finset ℕ) :=
  ((S ×ˢ S) ×ˢ S).image (fun t => t.1.1+t.1.2-t.2) ∪
    (S ×ˢ S).image (fun t => (t.1+t.2)/2) ∪ S

def Axis (f : ℕ → ℕ) (S : Finset ℕ) :=
  Set.InjOn f (↑S : Set ℕ) ∧ Sidon ↑(S.image f)

def Ruler (f : ℕ → ℕ) (I : Finset ℕ) :=
  let D := ((I ×ˢ I).filter (fun x => x.1 < x.2))
  Set.InjOn f (↑I : Set ℕ) ∧
    Set.InjOn (fun x : ℕ × ℕ => Nat.dist (f x.1) (f x.2)) (↑D : Set (ℕ × ℕ))

lemma axis_ruler {f : ℕ → ℕ} {S : Finset ℕ} (h : Axis f S) : Ruler f S := by
  refine ⟨h.1,?_⟩
  rintro ⟨i,j⟩ hi ⟨a,b⟩ ha he
  simp only [mem_coe,mem_filter,mem_product] at hi ha
  change Nat.dist (f i) (f j) = Nat.dist (f a) (f b) at he
  unfold Nat.dist at he
  have hi' := mem_image_of_mem f hi.1.1
  have hj' := mem_image_of_mem f hi.1.2
  have ha' := mem_image_of_mem f ha.1.1
  have hb' := mem_image_of_mem f ha.1.2
  have hne : f i ≠ f j := fun e => hi.2.ne (h.1 hi.1.1 hi.1.2 e)
  rcases (show f i+f b=f j+f a ∨ f i+f a=f j+f b by omega) with hh|hh
  · have h₁ := (h.2 _ hi' _ hb' _ hj' _ ha' hh).resolve_left hne
    exact Prod.ext (h.1 hi.1.1 ha.1.1 h₁)
      (h.1 hi.1.2 ha.1.2 (show f j = f b by omega))
  have h₁ := (h.2 _ hi' _ ha' _ hj' _ hb' hh).resolve_left hne
  have := h.1 hi.1.1 ha.1.2 h₁
  have := h.1 hi.1.2 ha.1.1 (by omega)
  omega

def triangle (S : Finset ℕ) := ((S ×ˢ S).filter (fun t => t.1 < t.2)) ∪
  S.image (fun x => (x,x))

lemma triangle_card (S : Finset ℕ) : (triangle S).card ≤ S.card.choose 2 + S.card := by
  apply (card_union_le _ _).trans
  rw [card_product_filter_lt]
  exact Nat.add_le_add_left card_image_le _

lemma sort_pair {S : Finset ℕ} {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ t ∈ triangle S, t.1+t.2=x+y := by
  rcases lt_trichotomy x y with h|h|h
  · exact ⟨(x,y),mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h⟩),rfl⟩
  · subst y
    exact ⟨(x,x),mem_union_right _ (mem_image.mpr ⟨x,hx,rfl⟩),rfl⟩
  exact ⟨(y,x),mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,h⟩),add_comm _ _⟩

/-- Arbitrary natural candidate lists and an arbitrary countable family of finite tests. -/
class RulerLists (family : outParam Type) where
  allowed : ℕ → ℕ → Prop
  tests : ℕ → Finset ℕ

variable {family : Type} [RulerLists family]

def eligible (i x : ℕ) := x < 2*i ∧ RulerLists.allowed i x
def second (f : ℕ → ℕ) (i : ℕ) := 2*i-f i

def window (i : ℕ) := RulerLists.tests i
def choices (i : ℕ) := (range (2*i)).filter (RulerLists.allowed i)

omit [RulerLists family] in
lemma away {S T : Finset ℕ} {x : ℕ} (h : x ∉ forbidden T) (hs : S ⊆ T) :
    x ∉ forbidden S := by
  exact fun ht => h ((show forbidden S ⊆ forbidden T by unfold forbidden;gcongr) ht)

omit [RulerLists family] in
lemma axis_sub {S T : Finset ℕ} {f g : ℕ → ℕ} (h : Axis f T)
    (hs : S ⊆ T) (he : ∀ i ∈ S, g i = f i) : Axis g S := by
  refine ⟨?_,?_⟩
  · intro i hi j hj ht
    exact h.1 (hs hi) (hs hj) ((he i hi).symm.trans (ht.trans (he j hj)))
  rw [show S.image g = S.image f from image_congr he]
  have hu := image_mono f hs
  exact fun a ha b hb c hc d hd => h.2 _ (hu ha) _ (hu hb) _ (hu hc) _ (hu hd)

def Both (f : ℕ → ℕ) (M : Finset ℕ) := Axis f M ∧ Axis (second f) M

omit [RulerLists family] in
lemma both_take {M S : Finset ℕ} {f g : ℕ → ℕ} (h : Both f S)
    (hs : M ⊆ S) (he : ∀ i ∈ M, g i = f i) : Both g M :=
  ⟨axis_sub h.1 hs he,axis_sub h.2 hs (fun i hi => by rw [second,second,he i hi])⟩

def slants (S : Finset ℕ) (c : ℕ) :=
  (triangle (S.erase c)).image (fun ab => ab.1+ab.2-c)

def midpoints (S : Finset ℕ) :=
  ((S ×ˢ S).filter (fun t => t.1 < t.2)).image (fun ab => (ab.1+ab.2)/2)

omit [RulerLists family] in
lemma trimmed_guard (S : Finset ℕ) :
    forbidden S ⊆ (S.biUnion (slants S)) ∪ midpoints S ∪ S := by
  intro x hx
  simp only [forbidden,mem_union] at hx ⊢
  rcases hx with (h|h)|h
  · obtain ⟨⟨⟨a,b⟩,c⟩,ht,rfl⟩ := mem_image.mp h
    simp only [mem_product] at ht
    obtain ⟨⟨ha,hb⟩,hc⟩ := ht
    by_cases hu : a = c
    · right;change a+b-c ∈ S;rw [hu,Nat.add_sub_cancel_left];exact hb
    by_cases hv : b = c
    · right;change a+b-c ∈ S;rw [hv,Nat.add_sub_cancel];exact ha
    obtain ⟨t,ht,he⟩ := sort_pair (mem_erase.mpr ⟨hu,ha⟩) (mem_erase.mpr ⟨hv,hb⟩)
    left;left
    exact mem_biUnion.mpr ⟨c,hc,mem_image.mpr ⟨t,ht,by change t.1+t.2-c=a+b-c;rw [he]⟩⟩
  · obtain ⟨⟨a,b⟩,ht,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    rcases lt_trichotomy a b with hl|hl|hl
    · left;right
      exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hl⟩,rfl⟩
    · right;change (a+b)/2 ∈ S
      rw [show (a+b)/2=a by omega];exact ha
    left;right
    exact mem_image.mpr ⟨(b,a),mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,hl⟩,by
      change (b+a)/2=(a+b)/2;rw [add_comm]⟩
  exact Or.inr h

omit [RulerLists family] in
lemma twice_triangle (s : ℕ) : 2*s.choose 2 + s ≤ s*s := by
  cases s with
  | zero => decide
  | succ s =>
    rw [Nat.choose_two_right,Nat.add_sub_cancel]
    have := Nat.div_mul_le_self ((s+1)*s) 2
    nlinarith

def expense (d : ℕ) := d^3+d

omit [RulerLists family] in
lemma expense_le {d e : ℕ} (h : d ≤ e) : expense d ≤ expense e := by
  unfold expense;gcongr

omit [RulerLists family] in
lemma guard_exact (S : Finset ℕ) : 2*(forbidden S).card ≤ expense S.card := by
  have hsl : (S.biUnion (slants S)).card ≤ S.card*((S.card-1).choose 2+(S.card-1)) := by
    apply card_biUnion_le.trans
    apply sum_le_card_nsmul
    intro c hc
    apply card_image_le.trans
    simpa only [card_erase_of_mem hc] using triangle_card (S.erase c)
  have hmid : (midpoints S).card ≤ S.card.choose 2 :=
    card_image_le.trans_eq card_product_filter_lt
  have hh := (card_le_card (trimmed_guard S)).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hsl hmid)) le_rfl))
  unfold expense
  generalize S.card = d at hh ⊢
  cases d with
  | zero => change (forbidden S).card ≤ 0 at hh;omega
  | succ d =>
    rw [Nat.add_sub_cancel] at hh
    have ht := Nat.mul_le_mul_left (d+1) (twice_triangle d)
    nlinarith [twice_triangle (d+1)]

omit [RulerLists family] in
lemma guard_image (S : Finset ℕ) (f : ℕ → ℕ) :
    2*(forbidden (S.image f)).card ≤ expense S.card :=
  (guard_exact _).trans (expense_le card_image_le)

#print axioms guard_image
#print axioms axis_ruler
#print axioms both_take
end JointGrid.Rulers
