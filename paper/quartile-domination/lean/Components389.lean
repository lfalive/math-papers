import Grid389

/-! The multigraph of outside vertices with exactly two seed neighbours.
Components are described by the cuts that no edge crosses. -/
open Finset SimpleGraph
namespace WoW389.Tree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (X : Finset V)

def links := Xᶜ.filter fun e => cnt G e X = 2
def ends (e : V) := X.filter (G.Adj e)

def closedSet (A : Finset V) : Prop :=
  ∀ e ∈ links G X, ∀ u ∈ ends G X e, ∀ v ∈ ends G X e, u ∈ A → v ∈ A

open scoped Classical in
def part (u : V) := X.filter fun v => ∀ A, closedSet G X A → u ∈ A → v ∈ A

def parts := X.image (part G X)

theorem is_link {e : V} (he : e ∈ links G X) :
    e ∉ X ∧ (ends G X e).card = 2 :=
  ⟨mem_compl.mp (mem_filter.mp he).1,(mem_filter.mp he).2⟩

theorem is_part {u v : V} :
    v ∈ part G X u ↔ v ∈ X ∧ ∀ A, closedSet G X A → u ∈ A → v ∈ A := by
  classical
  unfold part
  rw [mem_filter]

theorem part_self {u : V} (hu : u ∈ X) : u ∈ part G X u :=
  (is_part G X).mpr ⟨hu,fun _ _ h => h⟩

theorem part_subset (u : V) : part G X u ⊆ X := fun _ hv => ((is_part G X).mp hv).1

theorem closed_compl {A : Finset V} (h : closedSet G X A) : closedSet G X Aᶜ := by
  intro e he u hu v hv hx
  exact mem_compl.mpr fun hy => mem_compl.mp hx (h e he v hv u hu hy)

theorem part_same {u v : V} (_hu : u ∈ X) (hv : v ∈ part G X u) :
    part G X v = part G X u := by
  have hp := ((is_part G X).mp hv).2
  ext z
  rw [is_part,is_part]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · exact fun h A hA hx => h A hA (hp A hA hx)
  · intro h A hA hx
    apply h A hA
    by_contra hn
    exact mem_compl.mp (hp _ (closed_compl G X hA) (mem_compl.mpr hn)) hx

theorem part_eq {C : Finset V} (hc : C ∈ parts G X) {u : V} :
    u ∈ C ↔ u ∈ X ∧ part G X u = C := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
  exact ⟨fun hu => ⟨part_subset G X v hu,part_same G X hv hu⟩,fun ⟨h,he⟩ =>
    he ▸ part_self G X h⟩

theorem parts_pos {C : Finset V} (hc : C ∈ parts G X) : 0 < C.card := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
  exact card_pos.mpr ⟨v,part_self G X hv⟩

theorem edge_parts {e u v : V} (he : e ∈ links G X)
    (hu : u ∈ ends G X e) (hv : v ∈ ends G X e) : part G X v = part G X u :=
  part_same G X (mem_filter.mp hu).1 ((is_part G X).mpr
    ⟨(mem_filter.mp hv).1,fun _ h => h e he u hu v hv⟩)

theorem endpoint {e : V} (he : e ∈ links G X) : ∃ u, u ∈ ends G X e :=
  card_pos.mp (by rw [(is_link G X he).2]; decide)

def host (e : V) := if he : e ∈ links G X then part G X (endpoint G X he).choose else ∅

theorem host_eq {e u : V} (he : e ∈ links G X) (hu : u ∈ ends G X e) :
    host G X e = part G X u := by
  rw [host,dite_eq_left he]
  exact edge_parts G X he hu (endpoint G X he).choose_spec

theorem host_mem {e : V} (he : e ∈ links G X) : host G X e ∈ parts G X := by
  obtain ⟨u,hu⟩ := endpoint G X he
  rw [host_eq G X he hu]
  exact mem_image_of_mem _ (mem_filter.mp hu).1

def branches (C : Finset V) := (links G X).filter fun e => host G X e = C

theorem edge_sub {C : Finset V} {e : V} (he : e ∈ branches G X C) :
    ends G X e ⊆ C := by
  obtain ⟨h,hc⟩ := mem_filter.mp he
  rw [← hc]
  intro u hu
  rw [host_eq G X h hu]
  exact part_self G X (mem_filter.mp hu).1

theorem crossing {C A : Finset V} (hc : C ∈ parts G X) (ha : A ⊆ C) (hp : A.Nonempty)
    (hne : A ≠ C) :
    ∃ e ∈ branches G X C, ∃ u ∈ ends G X e, ∃ v ∈ ends G X e, u ∈ A ∧ v ∉ A := by
  by_contra hn
  have h : closedSet G X A := by
    intro e he u hu v hv hx
    have he' : e ∈ branches G X C := mem_filter.mpr
      ⟨he,(host_eq G X he hu).trans (((part_eq G X hc).mp (ha hx)).2)⟩
    exact Classical.byContradiction fun hy => hn ⟨e,he',u,hu,v,hv,hx,hy⟩
  obtain ⟨u,hu⟩ := hp
  have hr := ((part_eq G X hc).mp (ha hu)).2
  apply hne
  refine Subset.antisymm ha fun v hv => ?_
  rw [← hr] at hv
  exact ((is_part G X).mp hv).2 A h hu

theorem incident {C : Finset V} (hc : C ∈ parts G X) (hp : 2 ≤ C.card)
    {u : V} (hu : u ∈ C) : ∃ e ∈ branches G X C, G.Adj u e := by
  have hs : ({u}:Finset V) ⊆ C := singleton_subset_iff.mpr hu
  have hn : ({u}:Finset V) ≠ C := by rintro rfl; simp at hp
  obtain ⟨e,he,z,hz,_,_,h,_⟩ := crossing G X hc hs (singleton_nonempty u) hn
  rw [mem_singleton] at h
  subst z
  exact ⟨e,he,(mem_filter.mp hz).2.symm⟩

theorem size_le {C : Finset V} (hc : C ∈ parts G X) :
    C.card ≤ (branches G X C).card + 1 := by
  let E := fun A => (branches G X C).filter fun e => ends G X e ⊆ A
  let good := C.powerset.filter fun A => 0 < A.card ∧ A.card ≤ (E A).card+1
  have h0 : good.Nonempty := by
    obtain ⟨u,hu⟩ := card_pos.mp (parts_pos G X hc)
    exact ⟨{u},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hu),by simp⟩⟩
  obtain ⟨A,ha,hm⟩ := exists_max_image _ Finset.card h0
  obtain ⟨hac,hp,hw⟩ := mem_filter.mp ha
  by_cases hs : A = C
  · rw [hs] at hw
    exact hw.trans (Nat.succ_le_succ (card_le_card (filter_subset _ _)))
  obtain ⟨e,he,u,hu,v,hv,hx,hy⟩ :=
    crossing G X hc (mem_powerset.mp hac) (card_pos.mp hp) hs
  have huv : u ≠ v := fun h => hy (h ▸ hx)
  have ha' : ends G X e ⊆ insert v A := by
    have h : ({u,v}:Finset V) = ends G X e :=
      eq_of_subset_of_card_le (insert_subset hu (singleton_subset_iff.mpr hv)) (by
        rw [(is_link G X (mem_filter.mp he).1).2]; simp [huv])
    rw [← h]
    exact insert_subset (mem_insert_of_mem hx) (singleton_subset_iff.mpr (mem_insert_self _ _))
  have hne : e ∉ E A := fun h => hy ((mem_filter.mp h).2 hv)
  have he' : insert e (E A) ⊆ E (insert v A) := by
    apply insert_subset
    · exact mem_filter.mpr ⟨he,ha'⟩
    · intro d hd
      obtain ⟨hh,hsub⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨hh,hsub.trans (subset_insert _ _)⟩
  have hz := card_le_card he'
  rw [card_insert_of_notMem hne] at hz
  have hg : insert v A ∈ good := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (edge_sub G X he hv)
      (mem_powerset.mp hac)),?_⟩
    rw [card_insert_of_notMem hy]
    omega
  have := hm _ hg
  rw [card_insert_of_notMem hy] at this
  omega

#print axioms size_le
#print axioms incident
end
end WoW389.Tree
