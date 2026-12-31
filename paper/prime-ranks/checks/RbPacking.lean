import RbRuns
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

open Finset
namespace RankSpacing
abbrev Edges := Finset (ℕ × ℕ)

def verts (M : Edges) := M.image Prod.fst ∪ M.image Prod.snd
def packing (M : Edges) := ∀ T ⊆ M, (verts T).card=2*T.card
def awake (A : Finset ℕ) (M : Edges) := verts M ⊆ A
def hit (E : Edges) (A : Finset ℕ) (s : ℕ) :=
  ∃ M ⊆ E, packing M ∧ awake A M ∧ s≤M.card

variable {A : Finset ℕ} {M E : Edges} {x y : ℕ}

theorem verts_insert : verts (insert (x,y) M) = insert x (insert y (verts M)) := by
  ext t
  simp only [verts,mem_union,image_insert,mem_insert]
  tauto

theorem verts_mono (h : M ⊆ E) : verts M ⊆ verts E :=
  union_subset_union (image_mono _ h) (image_mono _ h)

theorem ends (he : (x,y)∈M) : x∈verts M ∧ y∈verts M :=
  ⟨mem_union.mpr (Or.inl (mem_image.mpr ⟨(x,y),he,rfl⟩)),
   mem_union.mpr (Or.inr (mem_image.mpr ⟨(x,y),he,rfl⟩))⟩

theorem packing_add (h : packing M) (hn : x≠y) (hx : x∉verts M) (hy : y∉verts M) :
    packing (insert (x,y) M) := by
  intro T ht
  by_cases he : (x,y) ∈ T
  · let S := T.erase (x,y)
    have hs : S ⊆ M := by
      intro e ha
      have ha := mem_erase.mp ha
      exact (mem_insert.mp (ht ha.2)).resolve_left ha.1
    have hx' : x∉ insert y (verts S) := fun h =>
      hx (verts_mono hs ((mem_insert.mp h).resolve_left hn))
    have hy' : y∉ verts S := fun h => hy (verts_mono hs h)
    have he' : (x,y)∉S := notMem_erase _ _
    rw [←show insert (x,y) S=T from insert_erase he,verts_insert,
      card_insert_of_notMem hx',card_insert_of_notMem hy',h S hs,card_insert_of_notMem he']
    omega
  · exact h T (fun e ha => (mem_insert.mp (ht ha)).resolve_left (fun hh => he (hh ▸ ha)))

theorem cover_small {s : ℕ} (hE : ∀ e∈E, e.1≠e.2) (h : ¬hit E A s) :
    ∃ Z ⊆ A, Z.card < 2*s ∧ ∀ x ∈ A, ∀ y ∈ A, (x,y)∈E → x∈Z ∨ y∈Z := by
  classical
  let P := E.powerset.filter fun M => packing M ∧ awake A M
  have h0 : ∅ ∈ P := by simp [P,packing,awake,verts]
  obtain ⟨M,hm,hmax⟩ := exists_max_image P card ⟨_,h0⟩
  obtain ⟨hM,ha,hb⟩ := mem_filter.mp hm
  have hl : M.card<s := lt_of_not_ge (fun hs => h ⟨M,mem_powerset.mp hM,ha,hb,hs⟩)
  refine ⟨verts M,hb,by rw [ha _ (Subset.refl _)];omega,?_⟩
  intro x hx y hy he
  by_contra! hxy
  have ht : (x,y)∉M := fun hh => hxy.1 (ends hh).1
  have h' : insert (x,y) M ∈ P := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he (mem_powerset.mp hM)),
      packing_add ha (hE _ he) hxy.1 hxy.2,?_⟩
    unfold awake
    rw [verts_insert]
    exact insert_subset hx (insert_subset hy hb)
  have := hmax _ h'
  rw [card_insert_of_notMem ht] at this
  omega

end RankSpacing

#print axioms RankSpacing.verts_insert
#print axioms RankSpacing.verts_mono
#print axioms RankSpacing.ends
#print axioms RankSpacing.packing_add
#print axioms RankSpacing.cover_small
