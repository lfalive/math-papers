import ProbeVal389

/-! The low vertices, the roots, and their classes in the graph. -/
open Finset SimpleGraph
namespace WoW389.Probe
open Pri.Arith Shape WoW389.Probe.Batch

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

structure Frame (V : Type) where
  force : Finset V
  y : ℕ → V
  r : ℕ

namespace Frame
variable (E : Frame V)

def roots := (range E.r).image E.y
def part := E.force ∪ E.roots
def space := E.partᶜ
def flag (x : V) (j : ℕ) := if j<E.r ∧ G.Adj x (E.y j) then 1 else 0
def tag (x : V) := E.flag G x 0 + 2*E.flag G x 1 + 4*E.flag G x 2
def classes (j : ℕ) := E.space.filter fun x => E.tag G x = j
def patch (p : Plan) :=
  ((range E.r).filter fun j => bit p.mask j = 1).image E.y
def boost (p : Plan) := E.force ∪ E.patch p
def tiles : Shape :=
  ⟨Fintype.card V,(low G).card,E.r,fun j => E.tag G (E.y j),fun i => (E.classes G i).card⟩

structure Ready : Prop where
  small : E.r=0 ∨ E.r=2 ∨ E.r=3
  two : mult G = 2
  allLow : E.force ⊆ low G
  leaves : ∀ x, x ∉ E.force → 2 ≤ G.degree x
  amount : E.force.card = min (low G).card 2
  inj : Set.InjOn E.y (range E.r)
  root : ∀ j, j < E.r → G.degree (E.y j) = rootD j

structure Fit (s : Shape) : Prop where
  n : s.n = Fintype.card V
  a : s.a = (low G).card
  r : s.r = E.r
  rt : ∀ j, j < s.r → s.rt j = E.tag G (E.y j)
  size : ∀ j, j < s.width → s.size j = (E.classes G j).card

theorem tiles_fit : E.Fit G (E.tiles G) := ⟨rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

variable {G E} {s : Shape}
theorem bit_small (t j : ℕ) : bit t j ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2))

omit [DecidableEq V] in
theorem tag_small (he : Ready G E) (x : V) : E.tag G x < 2^E.r := by
  have h (j : ℕ) : E.flag G x j ≤ 1 := by unfold flag; split <;> omega
  have hz (j : ℕ) (hj : E.r ≤ j) : E.flag G x j = 0 :=
    ite_eq_right fun h => hj.not_gt h.1
  unfold tag
  have := h 0
  have := h 1
  have := h 2
  rcases he.small with h|h|h
  · rw [hz 0 (by omega),hz 1 (by omega),hz 2 (by omega),h]
    decide
  · rw [hz 2 (by omega),h]; norm_num; omega
  · rw [h]; norm_num; omega

omit [DecidableEq V] in
theorem tag_bit (he : Ready G E) (x : V) (j : ℕ) (hj : j<E.r) :
    bit (E.tag G x) j = if G.Adj x (E.y j) then 1 else 0 := by
  have h (i : ℕ) : E.flag G x i ≤ 1 := by unfold flag; split <;> omega
  have := h 0
  have := h 1
  have := h 2
  have ht : (if G.Adj x (E.y j) then 1 else 0 : ℕ) = E.flag G x j := by simp [flag,hj]
  rw [ht,tag,bit]
  have := he.small
  obtain rfl|rfl|rfl : j=0 ∨ j=1 ∨ j=2 := by omega
  all_goals norm_num; omega

theorem tag_lt (he : Ready G E) (hs : Fit G E s) (x : V) : E.tag G x < s.width := by
  rw [width,hs.r]
  exact tag_small he x

theorem away (he : Ready G E) : Disjoint E.force E.roots := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have hi := (mem_filter.mp (he.allLow hx)).2
  rw [he.root _ (mem_range.mp hj),rootD] at hi
  split at hi <;> omega

theorem roots_size (he : Ready G E) : E.roots.card = E.r := by
  rw [roots,card_image_of_injOn he.inj,card_range]

theorem roots_count (he : Ready G E) (v : V) :
    cnt G v E.roots = pop E.r (E.tag G v) := by
  rw [cnt,roots,filter_image,card_image_of_injOn (he.inj.mono (filter_subset _ _)),
    card_filter,pop,acc_eq]
  exact sum_congr rfl fun j hj => (tag_bit he v j (mem_range.mp hj)).symm

omit [Fintype V] in
theorem patch_sub (p : Plan) : E.patch p ⊆ E.roots :=
  image_subset_image (filter_subset _ _)

theorem patch_size (he : Ready G E) (p : Plan) : (E.patch p).card = pop E.r p.mask := by
  rw [patch,card_image_of_injOn (he.inj.mono (filter_subset _ _)),card_filter,pop,acc_eq]
  refine sum_congr rfl fun j _ => ?_
  have := bit_small p.mask j
  split <;> omega

theorem patch_count (he : Ready G E) (v : V) (p : Plan) :
    cnt G v (E.patch p) = touch E.r (E.tag G v) p.mask := by
  rw [cnt,patch,filter_image]
  rw [card_image_of_injOn (he.inj.mono (Subset.trans (filter_subset _ _) (filter_subset _ _))),
    filter_filter,card_filter,touch,acc_eq]
  refine sum_congr rfl fun j hj => ?_
  rw [tag_bit he _ _ (mem_range.mp hj)]
  have := bit_small p.mask j
  by_cases hf : G.Adj v (E.y j) <;> simp [hf]
  split <;> omega

omit [Fintype V] in
theorem boost_sub (p : Plan) : E.boost p ⊆ E.part := union_subset_union (Subset.refl _) (patch_sub p)

theorem boost_count (he : Ready G E) (v : V) (p : Plan) :
    cnt G v (E.boost p) = cnt G v E.force + touch E.r (E.tag G v) p.mask := by
  rw [boost,cnt_union G v ((away he).mono_right (patch_sub p)),patch_count he]

theorem tiles_disj (i j : ℕ) (h : i≠j) : Disjoint (E.classes G i) (E.classes G j) := by
  exact Finset.disjoint_left.mpr fun _ hi hj =>
    h ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

theorem covered (he : Ready G E) (hs : Fit G E s) :
    (range s.width).biUnion (E.classes G) = E.space := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hi).1
  intro hx
  exact mem_biUnion.mpr ⟨E.tag G x,mem_range.mpr (tag_lt he hs x),mem_filter.mpr ⟨hx,rfl⟩⟩

theorem grouped (he : Ready G E) (hs : Fit G E s) {X : Finset V} (hX : X ⊆ E.space)
    (f : V → ℕ) :
    ∑ x ∈ X, f x = ∑ i ∈ range s.width, ∑ x ∈ X ∩ E.classes G i, f x := by
  rw [← sum_fiberwise_of_maps_to (g := E.tag G)
    (fun x _ => mem_range.mpr (tag_lt he hs x)) f]
  refine sum_congr rfl fun i _ => sum_congr ?_ (fun _ _ => rfl)
  ext y
  simp only [classes,mem_filter,mem_inter]
  exact ⟨fun h => ⟨h.1,hX h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem card_groups (he : Ready G E) (hs : Fit G E s) {X : Finset V} (hX : X ⊆ E.space) :
    X.card = acc (fun i => (X ∩ E.classes G i).card) s.width := by
  simpa only [acc_eq,sum_const,smul_eq_mul,mul_one] using grouped he hs hX (fun _ => 1)

theorem count_root (he : Ready G E) (hs : Fit G E s) {X : Finset V} (hX : X ⊆ E.space)
    (j : ℕ) (hj : j<E.r) :
    cnt G (E.y j) X = acc (fun i => (X ∩ E.classes G i).card * bit i j) s.width := by
  rw [cnt,card_filter,grouped he hs hX,acc_eq]
  refine sum_congr rfl fun i _ => ?_
  rw [← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun x hx => ?_
  rw [← (mem_filter.mp (mem_inter.mp hx).2).2,tag_bit he x j hj]
  simp [G.adj_comm (v := x)]

theorem space_eq (he : Ready G E) (hs : Fit G E s) :
    acc s.size s.width + s.r + s.forced = s.n := by
  have h := card_groups he hs (Subset.refl E.space)
  have heq : E.space.card = acc s.size s.width := by
    rw [h,acc_eq,acc_eq]
    refine sum_congr rfl fun i hi => ?_
    rw [inter_eq_right.mpr (show E.classes G i ⊆ E.space from filter_subset _ _),hs.size i (mem_range.mp hi)]
  have hc : E.space.card + E.part.card = Fintype.card V := card_compl_add_card E.part
  rw [part,card_union_of_disjoint (away he),roots_size he,he.amount,heq] at hc
  rw [forced,hs.a,hs.r,hs.n]
  omega

theorem frame_degree (he : Ready G E) (v : V) :
    cnt G v E.force + pop E.r (E.tag G v) + cnt G v E.space = G.degree v := by
  have h := cnt_sum G v E.part
  rw [part,cnt_union G _ (away he),roots_count he] at h
  exact h

theorem root_degree (he : Ready G E) (hs : Fit G E s) (j : ℕ) (hj : j<s.r) :
    cnt G (E.y j) E.force + pop s.r (s.rt j) +
      acc (fun i => s.size i * bit i j) s.width = rootD j := by
  have hy : j<E.r := hs.r ▸ hj
  have h := frame_degree he (E.y j)
  rw [count_root he hs (Subset.refl _) _ hy,he.root _ hy,← hs.rt _ hj,← hs.r] at h
  rw [← h,acc_eq,acc_eq]
  refine congrArg _ (sum_congr rfl fun i hi => ?_)
  rw [inter_eq_right.mpr (show E.classes G i ⊆ E.space from filter_subset _ _),hs.size i (mem_range.mp hi)]

theorem space_degree (he : Ready G E) (hs : Fit G E s) (v : V) :
    G.degree v = s.offset (E.tag G v) (distribution G (E.classes G) v) +
      distribution G (E.classes G) v 0 + cnt G v E.force := by
  have h := frame_degree he v
  have hc : cnt G v E.space =
      ∑ i ∈ range s.width, distribution G (E.classes G) v i := by
    rw [cnt,card_filter,grouped he hs (Subset.refl _)]
    refine sum_congr rfl fun i _ => ?_
    rw [inter_eq_right.mpr (show E.classes G i ⊆ E.space from filter_subset _ _),distribution,cnt,card_filter]
  rw [hc,s.width_sum,← hs.r] at h
  unfold offset
  omega

theorem erase_eq (hs : Fit G E s) (v : V) (hv : v ∈ E.space) (j : ℕ) (hj : j<s.width) :
    ((E.classes G j).erase v).card = s.limit (E.tag G v) j := by
  rw [limit,hs.size _ hj]
  by_cases he : E.tag G v=j
  · rw [ite_eq_left he,card_erase_of_mem (show v∈E.classes G j from mem_filter.mpr ⟨hv,he⟩)]
  · rw [ite_eq_right he,erase_eq_of_notMem (show v ∉ E.classes G j from fun h => he (mem_filter.mp h).2),Nat.sub_zero]

#print axioms root_degree
#print axioms space_degree

end Frame
end WoW389.Probe
