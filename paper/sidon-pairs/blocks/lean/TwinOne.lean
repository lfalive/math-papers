import TwinPoint
namespace JointGrid.Whole
open Finset JointGrid.Rulers JointGrid.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {ι : Type*}

def lone (V S : Finset ℕ) :=
  forbidden V ∪ S.image (fun t => t/2) ∪ (S ×ˢ V).image (fun p => p.1-p.2)

def bad (V S : Finset ℕ) (i : ℕ) :=
  let D := lone V S ∪ V.image (fun a => (i+a)/3)
  D ∪ D.image (fun x => i-x) ∪ (V ×ˢ V).image (fun p => (i+p.1-p.2)/2)

def initial (e n : ℕ) := expense e + 2*(n+n*e+e) + e*e

theorem bad_le (V S : Finset ℕ) (i : ℕ) : (bad V S i).card ≤ initial V.card S.card := by
  have h : (lone V S).card ≤ (forbidden V).card + S.card + S.card*V.card := by
    unfold lone
    rw [←card_product]
    exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add le_rfl card_image_le)) card_image_le)
  let D := lone V S ∪ V.image (fun a => (i+a)/3)
  have hd : D.card ≤ (lone V S).card + V.card :=
    (card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)
  have h2 : (bad V S i).card ≤ D.card+D.card+V.card*V.card := by
    rw [←card_product]
    exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add le_rfl card_image_le)) card_image_le)
  unfold initial
  have := guard_exact V
  omega

structure Single (V S : Finset ℕ) (u : ℕ) : Prop where
  pass : Pass V u
  dbl : ∀ t ∈ S, u+u ≠ t
  add : ∀ t ∈ S, ∀ w ∈ V, u+w ≠ t

lemma single_of {V S : Finset ℕ} {u : ℕ} (h : u ∉ lone V S) : Single V S u := by
  unfold lone at h
  refine ⟨sufficient (fun hc => h (mem_union_left _ (mem_union_left _ hc))),?_,?_⟩
  · intro t ht he
    exact h (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨t,ht,by omega⟩)))
  · intro t ht w hw he
    exact h (mem_union_right _ (mem_image.mpr
      ⟨(t,w),mem_product.mpr ⟨ht,hw⟩,by dsimp;omega⟩))

structure Alone (V S : Finset ℕ) (r f : ι → ℕ) : Prop where
  low : ∀ i, f i ≤ r i
  reserved : ∀ i, r i ∈ S
  one : ∀ i s, Single V S (pt r f i s)
  joint : ∀ i s, Unblocked V (pt r f i s) (pt r f i (!s))

theorem alone_of {V S : Finset ℕ} {r f : ι → ℕ}
    (hr : ∀ i, r i ∈ S) (hf : ∀ i, f i ≤ r i)
    (hold : ∀ i, ∀ a ∈ V, ∀ b ∈ V, a+b ≠ r i)
    (h : ∀ i, f i ∉ bad V S (r i)) : Alone V S r f := by
  have h1 (i : ι) (s : Bool) : pt r f i s ∉ lone V S ∪ V.image (fun a => (r i+a)/3) := by
    intro ht
    apply h i
    apply mem_union_left
    cases s
    · exact mem_union_left _ ht
    · exact mem_union_right _ (mem_image.mpr
        ⟨r i-f i,ht,by have := hf i;omega⟩)
  have h2 (i) (s) := single_of (fun t => h1 i s (mem_union_left _ t))
  have h3 (i) (s) (a) (ha : a ∈ V) :
      pt r f i s + pt r f i s ≠ pt r f i (!s) + a := by
    intro he
    have := pt_sum (hf i) s
    exact h1 i s (mem_union_right _ (mem_image.mpr ⟨a,ha,by omega⟩))
  refine ⟨hf,hr,h2,?_⟩
  intro i s
  have ht := pt_sum (hf i) s
  refine ⟨fun he => (h2 i s).dbl _ (hr i) (by omega),?_,?_,h3 i s,?_⟩
  · intro a ha b hb he
    exact hold i a ha b hb (he.symm.trans ht)
  · intro a ha b hb he
    apply h i
    apply mem_union_right
    cases s
    · exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,by simp [pt] at ht he;dsimp;omega⟩
    · exact mem_image.mpr ⟨(b,a),mem_product.mpr ⟨hb,ha⟩,by simp [pt] at ht he;dsimp;omega⟩
  simpa using h3 i (!s)

#print axioms alone_of
#print axioms bad_le
end
end JointGrid.Whole
