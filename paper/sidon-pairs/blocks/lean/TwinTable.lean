import TwinSelect
namespace JointGrid.Whole
open Finset JointGrid.Rulers JointGrid.Multi
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {ι : Type*}

def ends (f : ℕ → ℕ) (T : Finset ℕ) := T.image f ∪ T.image (fun i => i - f i)

lemma mem_ends {f : ℕ → ℕ} {T : Finset ℕ} {p : ℕ} :
    p ∈ ends f T ↔ ∃ i ∈ T, f i=p ∨ i-f i=p := by
  simp only [ends,mem_union,mem_image]
  grind

def addr (B : Finset ℕ) (i : B) := i.val

def merge (B : Finset ℕ) (f : ℕ → ℕ) (g : B → ℕ) (i : ℕ) :=
  if h : i ∈ B then g ⟨i,h⟩ else f i

variable {B T S : Finset ℕ} {f : ℕ → ℕ} {g : B → ℕ} {L : ℕ → Finset ℕ}

lemma merge_old (h : Disjoint T B) {i} (hi : i ∈ T) : merge B f g i = f i :=
  dite_eq_right (disjoint_left.mp h hi)

lemma merge_new (i : B) : merge B f g i.val = g i := dite_eq_left i.property

lemma ends_merge (h : Disjoint T B) :
    ends (merge B f g) (T ∪ B) = ends f T ∪ fresh (addr B) g := by
  ext p
  rw [mem_union,mem_ends,mem_ends]
  constructor
  · rintro ⟨i,hi,hp⟩
    rcases mem_union.mp hi with ht|hb
    · rw [merge_old h ht] at hp
      exact .inl ⟨_,ht,hp⟩
    right
    let j : B := ⟨i,hb⟩
    rw [show merge B f g i = g j from merge_new j] at hp
    rcases hp with he|he
    · exact mem_image.mpr ⟨(j,false),mem_univ _,he⟩
    · exact mem_image.mpr ⟨(j,true),mem_univ _,he⟩
  · rintro (⟨i,hi,hp⟩|hp)
    · exact ⟨i,mem_union_left _ hi,by rwa [merge_old h hi]⟩
    obtain ⟨⟨i,b⟩,_,he⟩ := mem_image.mp hp
    refine ⟨i.val,mem_union_right _ i.property,?_⟩
    rw [merge_new]
    cases b
    · exact .inl he
    · exact .inr he

structure Filled (L : ℕ → Finset ℕ) (S T : Finset ℕ) (f : ℕ → ℕ) : Prop where
  fromList : ∀ i ∈ T, f i ∈ L i
  size : (ends f T).card = 2*T.card
  sidon : Sidon (ends f T)
  remain : spare (ends f T) (S \ T)

def Feasible (L : ℕ → Finset ℕ) (S T : Finset ℕ) := ∃ f, Filled L S T f

theorem empty (L : ℕ → Finset ℕ) (S : Finset ℕ) : Feasible L S ∅ := by
  refine ⟨fun _ => 0,?_,?_,?_,?_⟩ <;> simp [ends,Sidon,spare]

theorem Filled.join (ht : Filled L S T f) (hd : Disjoint T B) (hg : ∀ i, g i ∈ L (addr B i))
    (h : Guard (ends f T) (S \ T) (addr B) g) : Filled L S (T ∪ B) (merge B f g) := by
  obtain ⟨h1,h2⟩ := h.grow ht.sidon
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · rw [merge_old hd hi]
      exact ht.fromList i hi
    · rw [show merge B f g i=g ⟨i,hi⟩ from merge_new ⟨i,hi⟩]
      exact hg ⟨i,hi⟩
  · rw [ends_merge hd,h2,ht.size,Fintype.card_coe,card_union_of_disjoint hd,mul_add]
  · rwa [ends_merge hd]
  · rw [ends_merge hd]
    apply h.spare ht.remain (sdiff_subset_sdiff (Subset.refl S) subset_union_left)
    intro i hi
    exact (mem_sdiff.mp hi).2 (mem_union_right _ i.property)

#print axioms Filled.join
end
end JointGrid.Whole
