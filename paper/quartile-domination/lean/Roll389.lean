import Draw389

/-! A batch of independent choices, with a distinguished large class at index zero. -/
open Finset SimpleGraph
namespace WoW389.Probe
open Pri.Arith Shape WoW389.Probe.Batch

abbrev Partition (V : Type) := ℕ → Finset V
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

namespace Shape
variable (s : Shape) (A : Partition V) (p : Plan)

def pieces (k : ℕ) := (range k).biUnion (fun j => A (j+1))
def regular (k : ℕ) (X : Finset V) := X ⊆ pieces A k ∧
  ∀ j, 0 < j → j ≤ k → (X ∩ A j).card = p.quota j
def scored (X : Finset V) := X ⊆ (range s.width).biUnion A ∧
  ∀ j, j < s.width → (X ∩ A j).card = p.quota j

def layer : ℕ → Batch V
  | 0 => Batch.empty V
  | k+1 => (layer k).join (draw (A (k+1)) (p.quota (k+1)))
def roll := (layer A p (s.width-1)).join (draw (A 0) (p.quota 0))
def distribution (v : V) : Vec := fun j => cnt G v (A j)
def full (i : ℕ) (v : Vec) :=
  con (s.cells p i v (s.width-1)) (two (s.limit i 0) (v 0) (p.quota 0))

theorem width_pos : 0 < s.width := Nat.pow_pos (by omega)

theorem mask_range : (range s.width) = insert 0 ((range (s.width-1)).image (·+1)) := by
  ext j
  simp only [mem_range,mem_insert,mem_image]
  have := s.width_pos
  constructor
  · intro hj
    by_cases hz : j=0
    · exact Or.inl hz
    · exact Or.inr ⟨j-1,by omega,by omega⟩
  · rintro (rfl|⟨k,hk,rfl⟩) <;> omega

theorem width_bi : (range s.width).biUnion A = A 0 ∪ pieces A (s.width-1) := by
  rw [s.mask_range,biUnion_insert]
  unfold pieces
  ext x
  simp

theorem width_sum (f : Vec) :
    ∑ j ∈ range s.width, f j = f 0 + acc (fun j => f (j+1)) (s.width-1) := by
  rw [acc_eq,add_comm,← sum_range_succ',Nat.sub_add_cancel s.width_pos]

theorem width_prod (f : Vec) : ∏ j ∈ range s.width, f j =
    (∏ j ∈ range (s.width-1), f (j+1)) * f 0 := by
  rw [← prod_range_succ',Nat.sub_add_cancel s.width_pos]

theorem mults_eq (f : Vec) (k : ℕ) : mults f k = ∏ i ∈ range k, f i := by
  induction k with
  | zero => simp [mults]
  | succ k ih => rw [mults,ih,prod_range_succ]

theorem layer_mass (k : ℕ) : (layer A p k).mass =
    ∏ j ∈ range k, Lottery.choose (A (j+1)).card (p.quota (j+1)) := by
  induction k with
  | zero => simp [layer,mass,Batch.empty]
  | succ k ih => rw [layer,mass_join,mass_draw,ih,prod_range_succ]

theorem roll_mass (ha : ∀ j, j < s.width → (A j).card = s.size j) :
    p.weight*(s.roll A p).mass = s.weight p := by
  rw [weight,mults_eq]
  have eq : ∏ j ∈ range s.width, Lottery.choose (s.size j) (p.quota j) =
      ∏ j ∈ range s.width, Lottery.choose (A j).card (p.quota j) :=
    prod_congr rfl fun j hj => by rw [ha _ (mem_range.mp hj)]
  rw [eq,s.width_prod,roll,mass_join,layer_mass,mass_draw]

theorem disj_pieces (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (k j : ℕ)
    (h : j=0 ∨ k < j) : Disjoint (pieces A k) (A j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp hx
  have := mem_range.mp hi
  exact Finset.disjoint_left.mp (hd (i+1) j (by omega)) he hy

theorem fresh {X Y U : Finset V} (h : Disjoint X U) : (X ∪ Y) ∩ U = Y ∩ U := by
  rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp h,empty_union]

theorem layer_good (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (k : ℕ) :
    (layer A p k).Good (regular A p k) := by
  induction k with
  | zero => exact fun _ _ => ⟨empty_subset _,fun _ _ _ => by omega⟩
  | succ k ih =>
    rw [layer]
    refine good_join ih (good_draw _ _) ?_
    rintro X Y ⟨hx,ht⟩ ⟨hy,hs⟩
    constructor
    · rw [pieces,range_add_one,biUnion_insert,union_comm]
      exact union_subset_union hy hx
    intro j hj hk
    by_cases he : j=k+1
    · subst j
      rw [fresh ((disj_pieces A hd k (k+1) (by omega)).mono_left hx),
        inter_eq_left.mpr hy,hs]
    rw [union_comm,fresh ((hd (k+1) j (Ne.symm he)).mono_left hy),ht _ hj (by omega)]

theorem roll_good (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    (s.roll A p).Good (s.scored A p) := by
  rw [roll]
  refine good_join (layer_good A p hd _) (good_draw _ _) ?_
  rintro X Y ⟨hx,ht⟩ ⟨hy,hs⟩
  constructor
  · rw [s.width_bi,union_comm]
    exact union_subset_union hy hx
  intro j hj
  by_cases he : j=0
  · subst j
    rw [fresh ((disj_pieces A hd _ 0 (by omega)).mono_left hx),inter_eq_left.mpr hy,hs]
  rw [union_comm,fresh ((hd 0 j (Ne.symm he)).mono_left hy),ht _ (by omega) (by omega)]

theorem layer_pair (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (i : ℕ) (v : V)
    (ha : ∀ j, j < s.width → ((A j).erase v).card = s.limit i j)
    (k : ℕ) (hk : k < s.width) :
    (layer A p k).Pair G v (s.cells p i (distribution G A v) k) := by
  induction k with
  | zero => rw [cells,layer]; exact pair_empty _ _
  | succ k ih =>
    rw [cells,layer,← ha (k+1) hk]
    refine Pair.join _ _ (ih (by omega)) (pair_draw _ _ _ _) ?_
    intro x hx y hy
    exact (disj_pieces A hd k (k+1) (by omega)).mono
      (layer_good A p hd k _ hx).1 (good_draw _ _ _ hy).1

theorem roll_pair (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (i : ℕ) (v : V)
    (ha : ∀ j, j < s.width → ((A j).erase v).card = s.limit i j) :
    (s.roll A p).Pair G v (s.full p i (distribution G A v)) := by
  rw [full,roll,← ha 0 s.width_pos]
  refine Pair.join _ _ (layer_pair G s A p hd i v ha _ (by have := s.width_pos; omega))
    (pair_draw _ _ _ _) ?_
  intro x hx y hy
  exact (disj_pieces A hd (s.width-1) 0 (by omega)).mono
    (layer_good A p hd _ _ hx).1 (good_draw _ _ _ hy).1

#print axioms roll_mass
#print axioms roll_good
#print axioms roll_pair

end Shape
end WoW389.Probe
