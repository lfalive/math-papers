import PairSplit389
import Places389

/-! Whole matching pairs and the remaining single labels in a neighbourhood. -/
open Finset SimpleGraph
namespace WoW389.Anchor.Mates
noncomputable section
open Lottery WoW389.Tree
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable (M : Mates G) (x y : V)

def others := (G.neighborFinset x).erase (M.p x)
def full := M.opposite (M.others x) (M.others x)
def singles := (M.others x).filter fun y => M.p y ∉ M.others x
def q := (M.full x).card/2
def kind := if y = M.p x then 0 else if y ∈ M.singles x then 1 else 2
def left := (M.singles x).erase y

omit [DecidableEq V] in
theorem n_member : M.p x ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).mpr (M.adj x)

theorem others_card : (M.others x).card = G.degree x-1 := by
  rw [others,card_erase_of_mem (M.n_member x),card_neighborFinset_eq_degree]

theorem total : (M.full x).card + (M.singles x).card = G.degree x-1 := by
  rw [← M.others_card,full,singles,opposite]
  exact card_filter_add_card_filter_not (s := M.others x) (fun y => M.p y ∈ M.others x)

theorem full_hits {X : Finset V} (h : M.trial X) :
    2*Lottery.hits (M.full x) X = (M.full x).card := by
  have e := M.dual_hits (M.full x) h
  rw [full,M.flip_opp] at e
  exact (two_mul _).trans e

theorem full_eq : (M.full x).card = 2*M.q x := by
  have h := M.full_hits x M.valid
  rw [q]
  omega

theorem single_card : (M.singles x).card = loose (G.degree x) (M.q x) := by
  have e := M.total x
  rw [M.full_eq] at e
  unfold loose
  omega

theorem single_clean : M.clean (M.singles x) := by
  intro u hu h
  exact (mem_filter.mp hu).2 (mem_filter.mp h).1

theorem single_out : x ∉ M.singles x ∧ M.p x ∉ M.singles x := by
  simp [singles,others]

theorem full_others {X : Finset V} (h : M.trial X) :
    Lottery.hits (M.others x) X = M.q x + Lottery.hits (M.singles x) X := by
  have hc := M.full_hits x h
  rw [M.full_eq] at hc
  have e : M.others x = M.full x ∪ M.singles x := by
    ext y
    simp only [full,opposite,singles,mem_union,mem_filter]
    tauto
  have hd : Disjoint (M.full x) (M.singles x) :=
    disjoint_left.mpr fun _ hm hh => (mem_filter.mp hh).2 (mem_filter.mp hm).2
  have hh : Lottery.hits (M.full x) X = M.q x := by omega
  conv_lhs => rw [e]
  rw [Lottery.hits,union_inter_distrib_right,
    card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)]
  change Lottery.hits (M.full x) X + _ = _
  rw [hh]
  rfl

theorem hits_count (X : Finset V) :
    cnt G x X = Lottery.hits (G.neighborFinset x) X := by
  have e : X.filter (G.Adj x) = G.neighborFinset x ∩ X := by ext u; simp [and_comm]
  rw [cnt,e]; rfl

theorem observed {X : Finset V} (h : M.trial X) :
    nonmate G X x = M.q x + Lottery.hits (M.singles x) X := by
  have he : G.neighborFinset x = insert (M.p x) (M.others x) :=
    (insert_erase (M.n_member x)).symm
  have hp : M.p x ∉ M.others x := notMem_erase _ _
  rw [← M.full_others x h,nonmate,hits_count,he]
  by_cases hx : x ∈ X
  · have hs : M.p x ∉ X := fun hh => (h _).mp hh hx
    simp [Lottery.hits,mark,hx,insert_inter_of_notMem hs]
  · have hs := (h _).mpr hx
    simp [Lottery.hits,mark,hx,insert_inter_of_mem hs,hp]

theorem kind_zero : M.kind x y = 0 ↔ y=M.p x := by
  by_cases h : y=M.p x <;> simp [kind,h]; split <;> decide

theorem kind_symm : M.kind x y = 0 ↔ M.kind y x = 0 := by
  rw [M.kind_zero,M.kind_zero]
  exact ⟨fun h => by rw [h,M.back],fun h => by rw [h,M.back]⟩

theorem kind_one : M.kind x y = 1 ↔ y ∈ M.singles x := by
  by_cases h : y=M.p x
  · subst y
    simp [kind,(M.single_out x).2]
  simp [kind,h]

theorem in_whole (he : G.Adj x y) (h : M.kind x y=2) : y ∈ M.full x := by
  have h1 : y ≠ M.p x := fun hx => by simp [kind,hx] at h
  have hs : y ∉ M.singles x := fun hy =>
    (by omega : M.kind x y ≠ 1) ((M.kind_one x y).mpr hy)
  have ho : y ∈ M.others x := mem_erase.mpr ⟨h1,(G.mem_neighborFinset _ _).mpr he⟩
  exact mem_filter.mpr ⟨ho,by by_contra hn; exact hs (mem_filter.mpr ⟨ho,hn⟩)⟩

theorem ok_kind (he : G.Adj x y) : ok (G.degree x) (M.q x) (M.kind x y) := by
  have h1 := M.total x
  rw [M.full_eq] at h1
  refine ⟨by omega,by unfold kind; split_ifs <;> omega,?_,?_⟩
  · intro h
    rw [← M.single_card]
    exact card_pos.mpr ⟨y,(M.kind_one _ _).mp h⟩
  · intro h
    have h2 := card_pos.mpr ⟨y,M.in_whole x y he h⟩
    rw [M.full_eq] at h2
    omega

theorem left_card : (M.left x y).card = rem (G.degree x) (M.q x) (M.kind x y) := by
  simp only [left,rem,free,M.kind_one,← M.single_card]
  split
  next h => exact card_erase_of_mem h
  next h => rw [erase_eq_of_notMem h,Nat.sub_zero]

theorem left_free : M.clean (M.left x y) :=
  M.clean_sub (M.single_clean x) (erase_subset _ _)

theorem left_x : x ∉ M.left x y ∧ M.p x ∉ M.left x y :=
  ⟨fun h => (M.single_out x).1 ((erase_subset _ _) h),
     fun h => (M.single_out x).2 ((erase_subset _ _) h)⟩

theorem left_y (he : G.Adj x y) : y ∉ M.left x y ∧ M.p y ∉ M.left x y := by
  refine ⟨notMem_erase _ _,?_⟩
  by_cases h : y=M.p x
  · subst y
    rw [M.back]
    exact (M.left_x _ _).1
  intro hy
  have hh := (mem_filter.mp (mem_erase.mp hy).2).2
  rw [M.back] at hh
  exact hh (mem_erase.mpr ⟨h,(G.mem_neighborFinset _ _).mpr he⟩)

theorem left_obs {X : Finset V} (h : M.trial X) :
    nonmate G X x = M.q x+Lottery.hits (M.left x y) X + free (M.kind x y)*mark X y := by
  simp only [M.observed x h,free,M.kind_one]
  by_cases hy : y ∈ M.singles x
  · have he : M.singles x = insert y (M.left x y) := (insert_erase hy).symm
    rw [ite_eq_left hy,he,one_mul]
    have hz : y ∉ M.left x y := notMem_erase _ _
    by_cases hx : y ∈ X <;>
      simp [Lottery.hits,mark,hx,insert_inter_of_mem,insert_inter_of_notMem,hz,add_assoc]
  · simp [left,hy]

#print axioms observed
#print axioms left_obs
end
end WoW389.Anchor.Mates
