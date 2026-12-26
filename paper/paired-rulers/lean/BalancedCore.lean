import RulerCore
import BalancedLines
import RulerLimit
open Finset
open scoped Classical
noncomputable section
namespace JointGrid.Rulers

variable {family : Type} [RulerLists family]

def intercept (e : Eqn) := (e.2.2:ℝ)/(e.1:ℝ)
omit [RulerLists family] in
lemma no_cut {e : Eqn} {x y : ℕ} (hn : e.1 ≠ 0)
    (h : (x:ℝ) ≠ slope e * y + intercept e) :
    e.1*(x:ℤ)+e.2.1*(y:ℤ) ≠ e.2.2 := by
  intro eq
  have hf : (e.1:ℝ)*x+(e.2.1:ℝ)*y = (e.2.2:ℝ) := by exact_mod_cast eq
  apply h
  have ht := Int.cast_ne_zero (α:=ℝ) |>.mpr hn
  dsimp [slope,intercept]
  field_simp
  linarith

omit [RulerLists family] in
lemma balanced_free (V : Finset ℕ) (f g : ℕ → ℕ) (a b : ℕ) {A B : Finset ℕ}
    (ha : cost V.card < 2*A.card) (hb : cost V.card < 2*B.card) :
    ∃ x ∈ A, ∃ y ∈ B, miss (cross (V.image f) ∪ (cross (V.image g)).image (pull a b)) x y := by
  let X := A.image fun i : ℕ => (i:ℝ)
  let Y := B.image fun j : ℕ => (j:ℝ)
  have hX : X.card = A.card := card_image_of_injective A (Nat.cast_injective (R:=ℝ))
  have hY : Y.card = B.card := card_image_of_injective B (Nat.cast_injective (R:=ℝ))
  let m (i : Slot) := slope (build f i)
  let p (i : Slot) := intercept (build f i)
  let q (i : Slot) := intercept (pull a b (build g (reflectSlot i)))
  have hm (i) (_ : i ∈ slots V) : m i ≠ 0 := (paired_slope a b f g i).2.1
  have hv := slot_count V
  obtain ⟨x,hx,y,hy,he⟩ := avoid_reciprocal _ m p q hm (A:=X) (B:=Y) (by omega) (by omega)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  refine ⟨i,hi,j,hj,?_⟩
  intro e hh
  rcases mem_union.mp hh with h|h
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp (slot_cover V f h)
    exact no_cut (paired_slope a b f g t).1 (he t ht).1
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  obtain ⟨t,ht,rfl⟩ := mem_image.mp (slot_cover V g hz)
  obtain ⟨hs,hs'⟩ := reflect_slot _ _ ht
  have h1 := (paired_slope a b f g (reflectSlot t)).2.2
  have h2 := (he _ hs).2
  unfold q m at h2
  rw [← h1.2,hs'] at h2
  rw [hs'] at h1
  exact no_cut h1.1 h2

variable {r a b : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}

theorem critical_half (hc : Critical r S) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hf : Fits r f (pairRest S a b)) :
    let T := pairRest S a b
    let c := (common r T a b).card
    2*(residual r T f a).card ≤ cost c ∨ 2*(residual r T f b).card ≤ cost c := by
  intro T c
  by_contra! h
  obtain ⟨x,hx,y,hy,hm⟩ := balanced_free (common r T a b) f (second f) a b h.1 h.2
  have ht : miss (joint r T f a b) x y := by
    intro e he
    apply hm e
    rcases mem_union.mp he with hl|hr
    · exact mem_union_left _ (mem_filter.mp hl).1
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mp hi).1)
  have hna : a ∉ T := by simp [T,pairRest]
  have hnb : b ∉ T := notMem_erase _ _
  have hh := (pair_fits hf hna hnb hab hx hy).mpr ht
  have h4 : insert a (insert b (pairRest S a b)) = S := by
    rw [pairRest,insert_erase (mem_erase.mpr ⟨hab.symm,hb⟩),insert_erase ha]
  rw [h4] at hh
  exact hc.1 ⟨_,hh⟩

def asymmetric (r : ℕ) (T : Finset ℕ) (a b : ℕ) :=
  let m := (touch r T a).card
  let n := (touch r T b).card
  let c := (common r T a b).card
  (choices a).card ≤ expense m + cost c/2 ∨ (choices b).card ≤ expense n + cost c/2

theorem critical_asymmetric (hc : Critical r S) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    asymmetric r (pairRest S a b) a b := by
  obtain ⟨f,hf⟩ := pair_works hc ha b
  have h1 := residual_budget r a (pairRest S a b) f
  have h2 := residual_budget r b (pairRest S a b) f
  have h3 := critical_half hc ha hb hab hf
  simp only [asymmetric]
  omega

def Thin (r : ℕ) (S : Finset ℕ) :=
  (∀ i ∈ S, (choices i).card ≤ expense (touch r (S.erase i) i).card) ∧
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
    limited r (pairRest S a b) a b ∧ asymmetric r (pairRest S a b) a b

theorem thin_core {P : ℕ → Prop} :
    ¬Global r P ↔ ∃ S : Finset ℕ, S.Nonempty ∧ InRange r P S ∧ Thin r S ∧ Critical r S := by
  rw [obstruction]
  constructor
  · rintro ⟨S,hs,hc⟩
    exact ⟨S,critical_nonempty hc,hs,⟨fun _ hi => critical_cap hc hi,fun _ ha _ hb hab =>
      ⟨critical_pair hc ha hb hab,critical_asymmetric hc ha hb hab⟩⟩,hc⟩
  rintro ⟨S,_,hs,_,hc⟩
  exact ⟨S,hs,hc⟩

theorem pair_criterion {P : ℕ → Prop} :
    Global r P ↔ ∀ S : Finset ℕ, S.Nonempty → InRange r P S → Thin r S → Works r S := by
  constructor
  · exact fun h S _ hs _ => finite_criterion.mp h S hs
  intro h
  by_contra hh
  obtain ⟨S,hn,hs,ht,hc⟩ := thin_core.mp hh
  exact hc.1 (h S hn hs ht)

#print axioms balanced_free
#print axioms critical_half
#print axioms critical_asymmetric
#print axioms thin_core
#print axioms pair_criterion
end JointGrid.Rulers
